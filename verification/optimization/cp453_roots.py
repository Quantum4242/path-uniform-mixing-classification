"""Emit only root-identity checks and an inventory of frozen coefficient statements.
No re-evaluation of the old polynomial or DAG arithmetic is performed."""
import ast,json,re,sys
from collections import Counter
from pathlib import Path
src,dagfile,out,inventory=map(Path,sys.argv[1:5])
dag=json.loads(dagfile.read_text())
assert len(dag['nodes'])==817 and len(dag['roots'])==36
words=((),(1,1),(1,1,1,1),(2,))
patterns={}
lines=['import CP453Roots','namespace CP453RootData','open CP453Roots','set_option maxRecDepth 100000','set_option maxHeartbeats 0','def rows : Array Root := #[']
for number,(raw,js) in enumerate(dag['roots'].items()):
    b,p=ast.literal_eval(raw); p=tuple(p); assert b in (0,1) and len(js)==16
    patterns[(b,p)]=number
    K=max(p,default=0); c=Counter(p); bins='['+','.join(str(c[k]) for k in range(K+1))+']'
    for pos,(x,y) in enumerate((x,y) for x in words for y in words):
        j=js[pos]; assert 0<=j<817
        word='['+','.join('false' if a==1 else 'true' for a in x+y)+']'
        lines.append(f'  ⟨{"true" if b else "false"},{word},{K},{len(p)},{bins},{j}⟩,')
lines+= [']','def rowAt (i : ℕ) : Root := rows[i]?.getD ⟨false,[],0,0,[],0⟩','def check (i : ℕ) : Bool := checkRoot (rowAt i)']
for i in range(18):
    lines += [f'theorem checked_chunk{i} : (List.range 32).all (fun k => check ({32*i}+k)) = true := by','  decide +kernel']
lines+=['theorem checked_all (i : ℕ) (hi : i < 576) : check i = true := by']
for i in range(17):
    lines += [f'  by_cases h{i} : i < {32*(i+1)}',f'  · exact CP446Readout.chunk_sound check {32*i} 32 i checked_chunk{i} (by omega) (by omega)']
lines+=['  exact CP446Readout.chunk_sound check 544 32 i checked_chunk17 (by omega) (by omega)','end CP453RootData']
lines += [f'#print axioms CP453RootData.checked_chunk{i}' for i in range(18)]+['#print axioms CP453RootData.checked_all']
out.write_text('\n'.join(lines)+'\n')
records=[]
for f in sorted((src/'PathUAM').glob('PathEvenFiniteGapQ*Coeff.lean')):
    m=re.fullmatch(r'PathEvenFiniteGapQ(\d+)B([01])Coeff',f.stem); assert m
    q,b=map(int,m.groups())
    original=f.read_text()
    heads=[]
    for h in re.finditer(r'^\s*private theorem cp294Key\d+\b',original,re.M):
        end=original.find(':= by',h.end())
        if end<0 or end-h.start()>6000: raise ValueError((f.name,h.start()))
        heads.append(original[h.start():end].strip())
    base=f.with_name(f.stem.removesuffix('Coeff')+'Base.lean')
    s=base.read_text()
    keys=re.search(r'^def keys : Finset Key := \{\s*([\s\S]*?)\}',s,re.M);assert keys
    hs=[tuple(map(int,k.split(','))) for k in re.findall(r'!\[([^\]\n]+)\]',keys[1])]
    vals={tuple(map(int,k.split(','))):int(v) for k,v in re.findall(r'if k = !\[([^\]\n]+)\] then (-?\d+) else',s)}
    assert len(hs)==len(vals) and set(hs)==set(vals)
    for k in hs:
        p=tuple(i for i in range(1,9) for _ in range(k[i]))
        idx=patterns[(b,p)]
        records.append(dict(q=q,b=b,key=k,n=sum(k),expected=vals[k],root_start=16*idx,source=f.name))
    records.append(dict(source=f.name,original_key_theorem_headers=heads))
defs={}
for name in ('PathEvenFiniteInteger','PathEvenFiniteLookup'):
    file=src/'PathUAM'/f'{name}.lean'
    s=file.read_text()
    defs[name]=s
assert sum('key' in a for a in records)==367
inventory.write_text(json.dumps({'records':records,'frozen_definitions':defs},ensure_ascii=False,indent=2))
print('CP453 ROOT MAPPING',576,'original coefficient rows',367,'patterns',len(patterns))
