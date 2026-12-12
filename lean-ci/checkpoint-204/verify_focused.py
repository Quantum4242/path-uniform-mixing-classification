#!/usr/bin/env python3
"""Run in the assembled, pinned Lean workspace via lake env python3.
Continue independent modules after failures; blocked modules are never
certified. The process fails unless every module and the root audit pass.
A fresh output directory is used, and no downloaded olean is accepted
for a PathUAM module. This script itself is not an audit result.
"""
import argparse, hashlib, json, os, re, subprocess, sys, tempfile
from pathlib import Path
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

ALLOWED={'propext','Classical.choice','Quot.sound'}
AX=re.compile(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$")

def audit(lines):
    names=[]; rejected=[]
    i=0
    while i<len(lines):
        line=lines[i].strip()
        i+=1
        if re.match(r"^'[^']+' depends on axioms: \[",line) and not line.endswith(']'):
            # Lean pretty-printer may wrap an axiom list across lines.
            while i<len(lines) and not line.endswith(']'):
                nxt=lines[i].strip()
                if not re.fullmatch(r'[A-Za-z0-9_., ]+\]?',nxt):
                    break
                line+=' '+nxt
                i+=1
        match=AX.fullmatch(line)
        if match:
            name,raw=match.groups()
            used={x.strip() for x in raw.split(',')} if raw else set()
            if used<=ALLOWED: names.append(name)
            else: rejected.append((name,sorted(used-ALLOWED)))
    return names,rejected

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--timeout',type=int,default=900)
    parser.add_argument('--lean',default='lean')
    parser.add_argument('--jobs',type=int,default=1)
    parser.add_argument('--targets',nargs='+',required=True)
    args=parser.parse_args()
    if not 1 <= args.jobs <= 4: parser.error("--jobs must be between 1 and 4")
    version=subprocess.check_output([args.lean,'--version'],text=True)
    if not re.search(r'4\.36\.0,.*611c117b',version): raise SystemExit('Unexpected Lean: '+version)
    sources={p.stem:p for p in Path('PathUAM').glob('*.lean')}
    root=Path('PathUAM.lean')
    imports=lambda p:set(re.findall(r'^import PathUAM\.(\w+)\s*$',p.read_text(encoding='utf-8-sig'),re.M))
    if imports(root)!=set(sources): raise SystemExit('Root imports differ from inventory')
    deps={n:imports(p) for n,p in sources.items()}
    for n,d in deps.items():
        if not d<=sources.keys(): raise SystemExit(f'Missing imports for {n}: {d-sources.keys()}')
    expected=defaultdict(list)
    for l in Path('audit-targets.txt').read_text(encoding='utf-8-sig').splitlines():
        if l.strip():
            n,t=l.split();expected[n].append(t)
    if set(expected)!=set(sources): raise SystemExit('Module audit inventory mismatch')
    for n,ts in expected.items():
        if len(ts)!=len(set(ts)): raise SystemExit(f'Duplicate audit target in {n}')
    root_targets=re.findall(r'^#print axioms (\S+)\s*$',root.read_text(encoding='utf-8-sig'),re.M)
    if not root_targets or len(root_targets)!=len(set(root_targets)) or not {t for ts in expected.values() for t in ts}<=set(root_targets): raise SystemExit('Root audit inventory invalid')
    build=Path(tempfile.mkdtemp(prefix='fresh-',dir=Path('.lake'))).resolve()
    (build/'PathUAM').mkdir();Path('audit').mkdir(exist_ok=True)
    env=os.environ.copy();env['LEAN_PATH']=str(build)+os.pathsep+env.get('LEAN_PATH','')
    status={}
    def compile_file(n,p,output,wanted):
        raw=Path('audit')/(n+'.raw.txt');log=Path('audit')/(n+'.log')
        with raw.open('w',encoding='utf-8') as stream:
            print('START',n,flush=True)
            try:
                code=subprocess.run([args.lean,'-j1','-o',str(output),str(p)],env=env,stdout=stream,stderr=subprocess.STDOUT,timeout=args.timeout).returncode
            except subprocess.TimeoutExpired:code=124
        report=raw.read_text(encoding='utf-8',errors='replace');got,rejected=audit(report.splitlines())
        passed=(code==0 and output.is_file() and sorted(got)==sorted(wanted) and not rejected and 'sorryAx' not in report and 'declaration uses' not in report)
        summary=f'exit={code} audited={len(got)} expected={len(wanted)} passed={passed}'
        log.write_text(version+'sha256='+hashlib.sha256(p.read_bytes()).hexdigest()+'\n'+report+'\n'+summary+'\n',encoding='utf-8')
        print(n,summary,flush=True)
        if not passed:
            output.unlink(missing_ok=True)
            lines=report.splitlines()
            keep=set()
            for i,line in enumerate(lines):
                if 'error:' in line or 'error(' in line:
                    keep.update(range(max(0,i-2),min(len(lines),i+75)))
            if keep:
                print('\n'.join(lines[i] for i in sorted(keep)),flush=True)
            else:
                print(report[-10000:],flush=True)
        return {'status':'passed' if passed else 'failed','exit':code,'audited':len(got),'expected':len(wanted),'rejected':rejected}
    selected=set()
    todo=list(args.targets)
    while todo:
        n=todo.pop()
        if n not in sources: raise SystemExit('Unknown target '+n)
        if n in selected: continue
        selected.add(n)
        todo.extend(deps[n])
    print('FOCUSED AUDIT',len(selected),'of',len(sources),'modules; no aggregate certification',flush=True)
    pending=set(selected)
    running={}
    # Prioritize prerequisites with the most transitive dependents, but
    # launch only after all direct dependencies passed their named audits.
    dependents={n:set() for n in sources}
    for n in sources:
        todo=list(deps[n]); seen=set()
        while todo:
            d=todo.pop()
            if d not in seen:
                seen.add(d); dependents[d].add(n); todo.extend(deps[d])
    def write_status():
        dest=Path('audit/status.json')
        tmp=dest.with_suffix('.tmp')
        tmp.write_text(json.dumps(status,indent=2),encoding='utf-8')
        tmp.replace(dest)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while pending or running:
            ready=sorted((n for n in pending if deps[n]<=status.keys()),
                         key=lambda n:(-len(dependents[n]),n))
            for n in ready:
                blocked=sorted(d for d in deps[n] if status[d]['status']!='passed')
                if blocked:
                    status[n]={'status':'blocked','dependencies':blocked}
                    pending.remove(n)
                    print('BLOCKED',n,blocked,flush=True)
                elif len(running)<args.jobs:
                    future=pool.submit(compile_file,n,sources[n],
                        build/'PathUAM'/(n+'.olean'),expected[n])
                    running[future]=n; pending.remove(n)
            write_status()
            if running:
                done,_=wait(tuple(running),return_when=FIRST_COMPLETED)
                for future in done:
                    n=running.pop(future); status[n]=future.result()
                write_status()
            elif pending and not any(deps[n]<=status.keys() for n in pending):
                raise SystemExit('Cyclic imports: '+str(sorted(pending)))
    assert set(status)==selected
    Path('audit/status.json').write_text(json.dumps(status,indent=2),encoding='utf-8')
    print('FOCUSED RESULT',sum(v['status']=='passed' for v in status.values()),'/',len(selected),flush=True)
    return 0 if all(v['status']=='passed' for v in status.values()) else 1

if __name__=='__main__':sys.exit(main())
