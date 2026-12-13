#!/usr/bin/env python3
"""CP314 DEVELOPMENT ONLY. Content-addressed incremental focused checks.
Never use this ledger as a fresh kernel certificate. The original strict full
verifier remains unchanged. Cached artifacts are not a trust anchor.
"""
import argparse, hashlib, json, os, re, subprocess, sys, tempfile, shutil, time, platform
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


def digest(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for data in iter(lambda:f.read(1024*1024),b''): h.update(data)
    return h.hexdigest()

def key(obj):
    return hashlib.sha256(json.dumps(obj,sort_keys=True,separators=(',',':')).encode()).hexdigest()

def environment_identity(lean,version):
    # Include actual external compiled inputs, not just the declared package revisions.
    prefix=Path(subprocess.check_output([lean,'--print-prefix'],text=True).strip()).resolve()
    roots=[Path(x).resolve() for x in os.environ.get('LEAN_PATH','').split(os.pathsep) if x]
    roots.append(prefix/'lib'/'lean')
    roots=list(dict.fromkeys(roots))
    h=hashlib.sha256()
    count=0
    for i,root in enumerate(roots):
        if not root.is_dir(): continue
        for p in sorted(root.rglob('*')):
            if not p.is_file() or not ('.olean' in p.name or p.suffix in ('.ilean','.so','.dylib','.dll')): continue
            rel=p.relative_to(root).as_posix()
            if rel.startswith('PathUAM/') or rel.startswith('PathUAM.'):
                raise SystemExit('Unexpected external project artifact: '+str(p))
            h.update(json.dumps([i,rel,digest(p)]).encode()+b'\n');count+=1
    if not count: raise SystemExit('No external Lean artifact identity')
    exe=prefix/'bin'/'lean'
    if not exe.is_file(): raise SystemExit('Cannot identify actual Lean binary')
    result=key({'version':version,'binary':digest(exe),'platform':platform.machine(),
                'external':h.hexdigest(),'external_count':count,
                'config':{n:digest(Path(n)) for n in ('lean-toolchain','lake-manifest.json','lakefile.toml')},
                'verifier':digest(Path(__file__)),
                'lean_num_threads':os.environ.get('LEAN_NUM_THREADS',''),
                'lean_args':['-j1','-o']})
    print('DEV external identity',result,count,'files',flush=True)
    return result

def artifacts(output):
    # Lean may produce companion files for the same module.
    return sorted(p for p in output.parent.glob(output.stem+'.*') if p.is_file() and
                  (p.name==output.name or p.name.startswith(output.name+'.') or p.suffix=='.ilean'))

def restore_entry(cache,identity,output,raw,wanted):
    entry=cache/key(identity)
    try:
        if not entry.is_dir() or entry.is_symlink(): return None
        m=json.loads((entry/'manifest.json').read_text())
        if m['identity']!=identity or m['exit']!=0: return None
        files=m['files']
        if output.name not in files or 'audit.txt' not in files: return None
        if set(p.name for p in entry.iterdir())!=set(files)|{'manifest.json'}: return None
        for n,sha in files.items():
            if n!='audit.txt' and not (n==output.name or n.startswith(output.name+'.') or n==output.stem+'.ilean'): return None
            p=entry/n
            if p.is_symlink() or not p.is_file() or digest(p)!=sha: return None
        report=(entry/'audit.txt').read_text()
        got,rejected=audit(report.splitlines())
        if sorted(got)!=sorted(wanted) or rejected or 'sorryAx' in report or 'declaration uses' in report: return None
        for n in files:
            if n=='audit.txt': shutil.copyfile(entry/n,raw)
            else: shutil.copyfile(entry/n,output.parent/n)
        return key({n:v for n,v in files.items() if n!='audit.txt'})
    except (OSError,ValueError,KeyError,TypeError): return None

def save_entry(cache,identity,output,raw):
    entry=cache/key(identity)
    tmp=Path(tempfile.mkdtemp(prefix='.pending-',dir=cache))
    try:
        files={}
        for p in artifacts(output)+[raw]:
            n='audit.txt' if p==raw else p.name
            shutil.copyfile(p,tmp/n);files[n]=digest(tmp/n)
        assert output.name in files
        (tmp/'manifest.json').write_text(json.dumps({'identity':identity,'exit':0,'files':files},sort_keys=True))
        # Single verifier process owns the cache. Replace corrupted entries.
        if entry.exists():
            if entry.is_symlink(): entry.unlink()
            else: shutil.rmtree(entry)
        tmp.rename(entry)
        return key({n:v for n,v in files.items() if n!='audit.txt'})
    finally:
        if tmp.exists(): shutil.rmtree(tmp)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--timeout',type=int,default=900)
    parser.add_argument('--lean',default='lean')
    parser.add_argument('--jobs',type=int,default=1)
    parser.add_argument('--targets',nargs='+',required=True)
    parser.add_argument('--cache-dir',type=Path,required=True)
    parser.add_argument('--slice-seconds',type=int,default=720)
    args=parser.parse_args()
    assert args.jobs==1, 'CP314 serial cache writer only'
    assert args.slice_seconds>0
    cache=args.cache_dir.resolve();cache.mkdir(parents=True,exist_ok=True)
    for p in cache.glob('.pending-*'):
        if p.is_dir() and not p.is_symlink(): shutil.rmtree(p)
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
    external=environment_identity(args.lean,version)
    initial={n:digest(p) for n,p in sources.items()}
    deadline=time.monotonic()+args.slice_seconds
    def compile_file(n,p,output,wanted):
        raw=Path('audit')/(n+'.raw.txt');log=Path('audit')/(n+'.log')
        identity={'module':n,'source':initial[n],'external':external,'targets':sorted(wanted),
                  'dependencies':{d:[status[d]['input_key'],status[d]['artifact_identity']] for d in sorted(deps[n])}}
        assert digest(p)==initial[n], 'source changed before audit'
        hit=restore_entry(cache,identity,output,raw,wanted)
        if hit is not None:
            print('DEV CACHE HIT',n,flush=True)
            return {'status':'passed','origin':'cache','input_key':key(identity),'artifact_identity':hit,'audited':len(wanted)}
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
        result={'status':'passed' if passed else 'failed','origin':'fresh-development','exit':code,'audited':len(got),'expected':len(wanted),'rejected':rejected}
        if passed:
            assert digest(p)==initial[n], 'source changed during audit'
            result['input_key']=key(identity)
            result['artifact_identity']=save_entry(cache,identity,output,raw)
        return result
    selected=set()
    todo=list(args.targets)
    while todo:
        n=todo.pop()
        if n not in sources: raise SystemExit('Unknown target '+n)
        if n in selected: continue
        selected.add(n)
        todo.extend(deps[n])
    print('DEVELOPMENT AUDIT ONLY',len(selected),'of',len(sources),'modules; no fresh or aggregate certification',flush=True)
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
            if pending and not running and time.monotonic()>=deadline:
                write_status()
                print('DEV CHECKPOINT',len(status),'/',len(selected),flush=True)
                return 1 if any(v['status']!='passed' for v in status.values()) else 75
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
    assert initial=={n:digest(p) for n,p in sources.items()}
    print('DEV RESULT ONLY',sum(v['status']=='passed' for v in status.values()),'/',len(selected),
          'cached',sum(v.get('origin')=='cache' for v in status.values()),flush=True)
    return 0 if all(v['status']=='passed' for v in status.values()) else 1

if __name__=='__main__':sys.exit(main())
