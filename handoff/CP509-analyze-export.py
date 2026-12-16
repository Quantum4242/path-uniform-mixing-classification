import sys, json, hashlib, re, time, collections
from array import array
from zipfile import ZipFile
from pathlib import Path
T=time.monotonic()
names=['']; name_ids={}
# 0 means no edge; store expr index + 1 to allow index zero.
a=array('I'); b=array('I'); c=array('I'); d=array('I')
# d = direct name reference (const/proj). 
records=[]; owners={}; kinds=collections.Counter(); missing=set()
sha=hashlib.sha256()
app=re.compile(rb'^\{"app":\{"arg":(\d+),"fn":(\d+)\},"ie":(\d+)\}\n$')
def record(items, kind):
    idx=len(records)
    ids=[]; roots=[]; refs=[]
    for item in items:
        ids.append(item['name']); roots.append(item['type'])
        if 'value' in item: roots.append(item['value'])
        refs.extend(item.get('all', [])); refs.extend(item.get('ctors', []))
        if 'induct' in item: refs.append(item['induct'])
        for rule in item.get('rules', []): roots.append(rule['rhs']); refs.append(rule['ctor'])
    for i in ids:
        if i in owners: raise ValueError(('duplicate declaration',i))
        owners[i]=idx
    records.append((ids,roots,refs,kind)); kinds[kind]+=len(ids)
with ZipFile('/tmp/cp509/solution.zip') as z:
    with z.open('solution.ndjson') as f:
        for n,line in enumerate(f,1):
            sha.update(line)
            if n==1:
                meta=json.loads(line); continue
            # applications dominate the input; avoid constructing JSON objects.
            m=app.match(line)
            if m:
                arg,fn,ix=map(int,m.groups())
                if ix!=len(a) or max(arg,fn)>=ix: raise ValueError(('app order',ix,len(a)))
                a.append(fn+1); b.append(arg+1); c.append(0); d.append(0); continue
            o=json.loads(line)
            if 'ie' in o:
                ix=o.pop('ie'); assert ix==len(a)
                k,v=next(iter(o.items())); A=B=C=D=0
                if k=='app': A=v['fn']+1;B=v['arg']+1
                elif k in ('lam','forallE'): A=v['type']+1;B=v['body']+1
                elif k=='letE': A=v['type']+1;B=v['value']+1; C=v['body']+1
                elif k=='proj': A=v['struct']+1;D=v['typeName']
                elif k=='const': D=v['name']
                elif k=='mdata': A=v['expr']+1
                elif k not in ('bvar','sort','natVal','strVal'): raise ValueError(k)
                if max(A,B,C)>ix: raise ValueError(('expr order',ix,A,B,C))
                a.append(A); b.append(B); c.append(C); d.append(D)
            elif 'in' in o:
                ix=o.pop('in'); assert ix==len(names)
                k,v=next(iter(o.items())); parent=names[v['pre']]
                seg=v['str'] if k=='str' else str(v['i'])
                name=(parent+'.' if parent else '')+seg
                names.append(name); name_ids[name]=ix
            elif 'il' in o: pass
            elif 'inductive' in o:
                v=o['inductive']; record(v['types']+v['ctors']+v['recs'],'inductive')
            else:
                k,v=next(iter(o.items()))
                assert k in ('def','thm','opaque','axiom','quot'),k
                record([v],k)
            if n%5000000==0: print('scan',n,'expressions',len(a),'seconds',round(time.monotonic()-T,1),flush=True)
expected='779e591fca694f59db952511234c76d36bf55853612e1548a1075a30559b1798'
assert sha.hexdigest()==expected,sha.hexdigest()
print('INDEX',n,len(names),len(a),len(records),len(owners),dict(kinds),'sec',round(time.monotonic()-T,1),flush=True)
# Count exact syntactic-reference closures of frozen declared records. For evaluation
# conservatively retain primitive/quot targets on every shard. No proof bytes altered.
base=['Quot','Quot.mk','Quot.lift','Quot.ind','propext','Classical.choice','Quot.sound','Nat.add','Nat.sub','Nat.mul','Nat.pow','Nat.gcd','Nat.div','Nat.mod','Nat.beq','Nat.ble','Nat.land','Nat.lor','Nat.xor','Nat.shiftLeft','Nat.shiftRight','String.ofList','Char.ofNat','List','eagerReduce','Nat','String','String.mk','Char','optParam','autoParam','semiOutParam']
def closure(labels):
    E=bytearray(len(a)); R=bytearray(len(records)); pending=[]; stack=[]; bad=set(); ne=nr=0
    def addname(i):
        r=owners.get(i)
        if r is None: bad.add(names[i]);return
        if not R[r]: R[r]=1;pending.append(r)
    for name in labels: addname(name_ids[name])
    # Avoid Python recursive calls through enormous expression DAG.
    while pending or stack:
        while pending:
            r=pending.pop();nr+=1
            ids,roots,refs,_=records[r]
            for i in refs: addname(i)
            stack.extend(roots)
        while stack:
            i=stack.pop()
            if E[i]:continue
            E[i]=1;ne+=1
            if d[i]:addname(d[i])
            if a[i]:stack.append(a[i]-1)
            if b[i]:stack.append(b[i]-1)
            if c[i]:stack.append(c[i]-1)
    return E,R,{'expr':ne,'records':nr,'constants':sum(len(records[i][0]) for i,r in enumerate(R) if r),'missing':sorted(bad)}
targets=[name for name in name_ids if name.startswith('CP494Statement.') and name in ['CP494Statement.classification','CP494Statement.grid_classification','CP494Statement.manuscript_grid']]
assert len(targets)==3,targets
print('TARGETS',targets,flush=True)
results=[]
for target in targets:
    E,R,info=closure(base+[target]);results.append((target,E,R,info));print(target,info,'sec',round(time.monotonic()-T,1),flush=True)
# Pairwise intersection: byte values are boolean.
import numpy as np
pairs={}
for i,(x,E,R,_) in enumerate(results):
    for y,F,S,_ in results[i+1:]:
        pairs[x+' + '+y]={'expr_intersection':int(np.count_nonzero(np.frombuffer(E,dtype=np.uint8)&np.frombuffer(F,dtype=np.uint8))),'record_intersection':int(np.count_nonzero(np.frombuffer(R,dtype=np.uint8)&np.frombuffer(S,dtype=np.uint8)))}
output={'sha256':sha.hexdigest(),'meta':meta,'lines':n,'names':len(names)-1,'expressions':len(a),'records':len(records),'constants':len(owners),'kinds':dict(kinds),'closures':{x:info for x,_,_,info in results},'pairwise':pairs,'elapsed_seconds':round(time.monotonic()-T,1)}
print(json.dumps(output,ensure_ascii=False),flush=True);Path('/tmp/cp509/analysis.json').write_text(json.dumps(output,ensure_ascii=False,indent=2))
