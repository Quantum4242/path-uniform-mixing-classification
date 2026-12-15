"""Emit only structural witnesses for existing CP443Data; no arithmetic recheck."""
import json,sys
from pathlib import Path
from collections import Counter
src,out=map(Path,sys.argv[1:3])
nodes=json.loads(src.read_text())['nodes'];assert len(nodes)==817
idx={(r['b'],tuple(r['word']),tuple(r['pattern'])):i for i,r in enumerate(nodes)}
assert len(idx)==817
def move(p,k,l):
    x=list(p)
    if k:x.remove(k)
    if l:x.append(l)
    return tuple(sorted(x))
def lst(xs):return '['+','.join(map(str,xs))+']'
lines=['import CP445State','namespace CP445Meta','open CP445State','set_option maxRecDepth 100000','set_option maxHeartbeats 0','def rows : Array Meta := #[']
pruned=terminal=transitions=0
for i,node in enumerate(nodes):
    b=node['b'];w=tuple(node['word']);p=tuple(node['pattern'])
    K=max(p,default=0);c=Counter(p);js=[]
    if sum(p)>sum(w):pruned+=1
    elif not w:terminal+=1
    else:
        a,*ds=w;ds=tuple(ds)
        if b and a==1:js.append(idx[b,ds,p])
        for k in range(K+1):
            if k and not c[k]:continue
            js.extend([idx[b,ds,move(p,k,k+a)],idx[b,ds,move(p,k,abs(k-a))]])
        transitions+=len(js)
    assert all(j<i for j in js)
    word=lst(['false' if a==1 else 'true' for a in w])
    assert set(w)<={1,2}
    bins=lst([c[k] for k in range(K+1)])
    lines.append(f'  ⟨ofBins {"true" if b else "false"} {word} {K} {len(p)} {bins},{lst(js)}⟩'+(',' if i+1<len(nodes) else ''))
lines+= [']','def rowAt (i : ℕ) : Meta := rows[i]?.getD ⟨ofBins false [] 0 0 [],[]⟩']
for j,start in enumerate(range(0,len(nodes),32)):
    size=min(32,len(nodes)-start)
    lines+=[f'theorem checked_chunk{j} : (List.range {size}).all (fun k => checkMeta rowAt ({start}+k) (CP443Data.rowAt ({start}+k))) = true := by','  decide +kernel']
lines+=['end CP445Meta']
for i in range(26):lines.append(f'#print axioms CP445Meta.checked_chunk{i}')
out.write_text('\n'.join(lines)+'\n')
print('CP445 structural witnesses',json.dumps({'nodes':len(nodes),'pruned':pruned,'terminal':terminal,'raw_transitions':transitions,'lines':len(lines),'bytes':out.stat().st_size}))
