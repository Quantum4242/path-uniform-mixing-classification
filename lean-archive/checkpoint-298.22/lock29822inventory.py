#!/usr/bin/env python3
"""Freeze the original named audit inventory before diagnostic splits.
Compare it after split/generator integration, before CP298.8 final audit.
Does not compile Lean or assert proof validity.
"""
from pathlib import Path
from collections import Counter
import argparse,hashlib,json,re
p=argparse.ArgumentParser()
p.add_argument('mode',choices=['freeze','compare'])
p.add_argument('workspace',type=Path)
p.add_argument('manifest',type=Path)
a=p.parse_args()
w=a.workspace;d=w/'PathUAM'
sources={f.stem:f for f in d.glob('*.lean')}
root=(w/'PathUAM.lean').read_text(encoding='utf-8-sig')
pat=r'^#print axioms (\S+)[ \t]*$'
imp=r'^import PathUAM\.(\w+)[ \t]*$'
rnames=re.findall(imp,root,re.M)
assert len(rnames)==len(set(rnames)) and set(rnames)==set(sources)
rows=[l.split() for l in (w/'audit-targets.txt').read_text(encoding='utf-8-sig').splitlines() if l.strip()]
assert all(len(x)==2 for x in rows)
owners={t:n for n,t in rows}
assert len(rows)==len(owners)==8552
assert set(owners.values())==set(sources)
root_targets=re.findall(pat,root,re.M)
assert len(root_targets)==len(set(root_targets))==8579
assert set(owners)<=set(root_targets)
def without_comments(s):
    """Mask only Lean line comments and nested block comments.
    Preserve quoted strings/identifiers and line breaks, conservatively
    retaining text that might be executable. Kernel audit is separate.
    """
    i=0; depth=0; quote=None; out=[]
    while i<len(s):
        c=s[i]
        if depth:
            if s.startswith('/-',i):
                depth+=1;out.append('  ');i+=2
            elif s.startswith('-/',i):
                depth-=1;out.append('  ');i+=2
            else:
                out.append('\n' if c=='\n' else ' ');i+=1
        elif quote:
            out.append(c);i+=1
            if quote=='"' and c=='\\' and i<len(s):
                out.append(s[i]);i+=1
            elif c==quote:quote=None
        elif s.startswith('/-',i):
            depth=1;out.append('  ');i+=2
        elif s.startswith('--',i):
            j=s.find('\n',i)
            if j<0:j=len(s)
            out.append(' '*(j-i));i=j
        else:
            # Lean character literals can contain a double quote. Do not
            # treat an identifier's trailing apostrophe as a quote.
            if c=="'" and i+2<len(s):
                j=i+3 if s[i+1]=='\\' else i+2
                if j<len(s) and s[j]=="'":
                    out.append(s[i:j+1]);i=j+1;continue
            out.append(c);i+=1
            if c=='"':quote='"'
            elif c=='«':quote='»'
    assert depth==0,'unclosed block comment'
    assert len(''.join(out))==len(s)
    return ''.join(out)

# Collect all actual static mismatches before failing, rather than requiring
# a separate assembly for every legacy declaration.
issues=[]
for n,f in sources.items():
    s=f.read_text(encoding='utf-8-sig')
    ts=re.findall(pat,s,re.M)
    wanted=[t for m,t in rows if m==n]
    # Legacy source modules use namespace-relative #print names. A
    # unique suffix match is a static inventory check only; the final
    # verifier still demands actual full names from Lean's audit output.
    resolved=[]
    for t in ts:
        candidates=[x for x in wanted if x==t or x.endswith('.'+t)]
        if len(candidates)!=1:
            issues.append((n,'ambiguous or missing printed target',t,candidates))
        else:resolved.append(candidates[0])
    if Counter(resolved)!=Counter(wanted):
        issues.append((n,'audit ownership mismatch',ts,wanted))
    if not set(re.findall(imp,s,re.M))<=set(sources):
        issues.append((n,'missing import'))
    try:
        code=without_comments(s)
    except AssertionError as exc:
        issues.append((n,'comment scanner',str(exc)))
        code=s
    for m in re.finditer(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',code,re.M):
        line=s.count('\n',0,m.start())+1
        issues.append((n,'forbidden source construct',line,m.group(0).strip()))
if issues:
    print(json.dumps(issues,ensure_ascii=False,indent=2),flush=True)
    raise SystemExit('Static inventory failed: '+str(len(issues))+' issues')
deps={n:set(re.findall(imp,f.read_text(encoding='utf-8-sig'),re.M)) for n,f in sources.items()}
pending=set(sources);done=set()
while pending:
    ready={n for n in pending if deps[n]<=done}
    assert ready,('cyclic dependencies',sorted(pending))
    pending-=ready;done|=ready
report={'module_count':len(sources),'module_targets':sorted(owners),'root_targets':sorted(root_targets),
        'root_extra_targets':sorted(set(root_targets)-set(owners)),
        'owners':dict(sorted(owners.items()))}
if a.mode=='freeze':
    assert len(sources)==365
    assert not a.manifest.exists(),'refuse to overwrite original inventory lock'
    a.manifest.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
else:
    original=json.loads(a.manifest.read_text())
    assert original['module_count']==365
    for k in ('module_targets','root_targets','root_extra_targets'):
        assert report[k]==original[k],('named inventory changed',k)
    print('Changed audit owners:',sum(report['owners'][t]!=original['owners'][t] for t in owners))
    print('Original modules:',original['module_count'],'actual compilation units:',len(sources))
print('PASS',a.mode,len(sources),'compilation units',len(owners),'module targets',len(root_targets),'root targets; no kernel certification')
