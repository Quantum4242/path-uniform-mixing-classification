"""Independent exact polynomial recurrence; no claim of Lean equivalence.
Each state omits zeros and n; coefficients are in ascending powers of n."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
from itertools import product
import json,re,sys,time
w=Path(sys.argv[1]);out=Path(sys.argv[2])
def add(a,b):
    c=[0]*max(len(a),len(b))
    for i,x in enumerate(a):c[i]+=x
    for i,x in enumerate(b):c[i]+=x
    while len(c)>1 and c[-1]==0:c.pop()
    return tuple(c)
def scale(a,m):return tuple(m*x for x in a) if m else (0,)
def mul(a,b):
    c=(0,)
    for i,x in enumerate(a):
        if x:c=add(c,(0,)*i+scale(b,x))
    return c
def evaluate(a,n):
    v=0
    for x in reversed(a):v=v*n+x
    return v
def move(p,x,y):
    q=list(p)
    if x:q.remove(x)
    if y:q.append(y)
    return tuple(sorted(q))
@lru_cache(None)
def read(b,word,p):
    if sum(p)>sum(word):return (0,)
    if not word:return (int(not p),)
    a,*tail=word;tail=tuple(tail)
    v=read(b,tail,p) if b and a==1 else (0,)
    # The zero coordinate multiplicity is n - len(p). Both shifts from
    # zero reach the same absolute value and must both be counted.
    v=add(v,mul((-len(p),1),scale(read(b,tail,move(p,0,a)),2)))
    for x,m in Counter(p).items():
        v=add(v,scale(add(read(b,tail,move(p,x,x+a)),read(b,tail,move(p,x,abs(x-a)))),m))
    return v
@lru_cache(None)
def numerator(b,p):
    words=((),(1,1),(1,1,1,1),(2,))
    amp=((0,0,20000),(0,-3707),(127,),(0,-1336))
    v=(0,)
    for i,j in product(range(4),repeat=2):
        v=add(v,mul(mul(amp[i],amp[j]),read(b,words[i]+words[j],p)))
    return v
start=time.monotonic()
rows=[];coeff_files=sorted((w/'PathUAM').glob('PathEvenFiniteGapQ*Coeff.lean'))
assert len(coeff_files)==26
node_counts=Counter()
for f in coeff_files:
    m=re.fullmatch(r'PathEvenFiniteGapQ(\d+)B([01])Coeff',f.stem)
    q,b=map(int,m.groups())
    base=f.with_name(f.stem.removesuffix('Coeff')+'Base.lean')
    s=base.read_text()
    keys=re.search(r'^def keys : Finset Key := \{\s*([\s\S]*?)\}',s,re.M)
    assert keys,(base,'keys')
    hs=[tuple(map(int,k.split(','))) for k in re.findall(r'!\[([^\]\n]+)\]',keys[1])]
    vals={tuple(map(int,k.split(','))):int(v) for k,v in re.findall(r'if k = !\[([^\]\n]+)\] then (-?\d+) else',s)}
    assert hs and len(hs)==len(set(hs))==len(vals) and set(hs)==set(vals),base
    for h in hs:
        assert len(h)==9 and min(h)>=0 and sum(i*m for i,m in enumerate(h))<=8
        n=sum(h);p=tuple(i for i in range(1,9) for _ in range(h[i]))
        poly=numerator(bool(b),p);v=evaluate(poly,n)
        assert v==vals[h],(q,b,n,p,v,vals[h])
        rows.append({'q':q,'b':b,'n':n,'pattern':p,'value':v,'polynomial':poly})
    coeff=f.read_text()
    node_counts['read_theorems']+=len(re.findall(r'^\s*private theorem cp294Read\d+\b',coeff,re.M))
    node_counts['key_theorems']+=len(re.findall(r'^\s*private theorem cp294Key\d+\b',coeff,re.M))
    node_counts['transfer_proofs']+=len(re.findall(r'^\s*have h[ul]\s*:',coeff,re.M))
    node_counts['interval_cases']+=len(re.findall(r'\binterval_cases\b',coeff))
    node_counts['kernel_decide']+=len(re.findall(r'\bdecide \+kernel\b',coeff))
report={'status':'independent exact arithmetic only; Lean bridge not yet proved','sectors':len(coeff_files),'rows':len(rows),'distinct_bias_patterns':len({(r['b'],r['pattern']) for r in rows}),'polynomial_read_states':read.cache_info().currsize,'max_polynomial_degree':max(len(r['polynomial'])-1 for r in rows),'original_source_structure':dict(node_counts),'elapsed_seconds':time.monotonic()-start}
out.write_text(json.dumps({'summary':report,'rows':rows},indent=2))
print('CP436 POLYNOMIAL',json.dumps(report))
