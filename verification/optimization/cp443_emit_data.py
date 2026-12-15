"""Translate the exact CP442 DAG artifact into Lean data and small kernel checks.
No proof of semantic agreement is inferred from the data generator."""
import json,sys
from pathlib import Path
inp,out=map(Path,sys.argv[1:3])
d=json.loads(inp.read_text());nodes=d['nodes']
assert len(nodes)==817 and len(d['roots'])==36
assert sum(len(x['edges']) for x in nodes)==1289
lines=['import CP443Coeff','namespace CP443Data','open CP443Coeff','set_option maxRecDepth 100000','set_option maxHeartbeats 0','def rows : Array Row := #[']
def ints(xs):
    assert all(type(x)==int for x in xs)
    return '['+','.join(str(x) for x in xs)+']'
for i,row in enumerate(nodes):
    c=row['constant'];assert len(c)==1 and type(c[0])==int
    es=[]
    for j,a in row['edges']:
        assert type(j)==int and 0<=j<i and len(a)<=2 and len(a)>0 and all(type(x)==int for x in a)
        a,b=(a+[0])[:2]
        es.append(f'({j},{a},{b})')
    lines.append(f'  ⟨{c[0]},[{",".join(es)}],{ints(row["value"])}⟩'+(',' if i+1<len(nodes) else ''))
lines+= [']','def rowAt (i : ℕ) : Row := rows[i]?.getD ⟨0,[],[]⟩','def values (i : ℕ) : List ℤ := (rowAt i).value']
for i,start in enumerate(range(0,len(nodes),32)):
    size=min(32,len(nodes)-start)
    lines+=[f'theorem checked_chunk{i} : (List.range {size}).all (fun j => checkRow values ({start}+j) (rowAt ({start}+j))) = true := by', '  decide +kernel']
lines+=['end CP443Data']
for i in range((len(nodes)+31)//32):lines.append(f'#print axioms CP443Data.checked_chunk{i}')
out.write_text('\n'.join(lines)+'\n')
print('CP443 concrete source',len(lines),'lines',out.stat().st_size,'bytes; 26 kernel check chunks, not semantic equivalence')
