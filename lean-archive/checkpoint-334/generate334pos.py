#!/usr/bin/env python3
"""Prepare a candidate for an explicitly selected unfinished Pos module only.
The pinned CP331 template was actually kernel-checked for q80b1.
This generator has NOT been Lean-tested for the other sectors.
Never run on a frozen Pos or a previously split source.
"""
from pathlib import Path
import ast,hashlib,json,re,sys
w=Path(sys.argv[1]); archive=Path(sys.argv[2]); q,b=map(int,sys.argv[3:5])
assert q in (70,98,100,110,112,130) and b in (0,1), 'q140 prior split requires separate inspection'
c,=[c for c in json.loads((archive/'checkpoint-334/pos-block-data.json').read_text())['cases'] if (c['q'],c['b'])==(q,b)]
n=c['n']; blocks=list(map(int,c['blocks'])); k=len(blocks); u=int(c['u']); mass=int(c['mass']); error=int(c['error'])
assert k==(n+1)//2 and sum(blocks)==error and -(q-1)*u-mass-2*error==int(c['gap'])>0
p=archive/'checkpoint-331/repair331q80b1.py'; raw=p.read_bytes()
assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()=='c39c804222d160d90747e12c2dd8d3a9308ed170'
s=raw.decode()
def replace(a,b):
    global s
    assert s.count(a)==1,a
    s=s.replace(a,b,1)
def value(name):
    tree=ast.parse(s)
    vals=[ast.literal_eval(x.value) for x in tree.body if isinstance(x,ast.Assign) and any(isinstance(t,ast.Name) and t.id==name for t in x.targets)]
    assert len(vals)==1
    return vals[0]
def assign(name,x):
    global s
    s,nre=re.subn(r'(?m)^'+name+r'=.*$',lambda m:name+'='+repr(x),s)
    assert nre==1
opts='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
bias=str(bool(b)).lower(); statement=f'theorem positive_integer : 0<fastGap {bias} {q-1} ({u}) literalR lookup := by'
assign('old',opts+statement+'\n  decide +kernel')
common=value('common').replace('Mark 19',f'Mark {n}').replace('Fin 19',f'Fin {n}').replace('Fin 10',f'Fin {k}').replace('true (-524322671488)',f'{bias} ({u})').replace('31394612919768',str(mass))
assign('common',common)
assign('blocks',[opts+f'theorem cp331_error_{i} : cp331BlockError {i} = {v} := by\n  decide +kernel' for i,v in enumerate(blocks)])
final=f'private def cp331BlockTable : Fin {k} → ℤ := !['+','.join(map(str,blocks))+']\n\n'
final+=f'private theorem cp331_block_table (i : Fin {k}) : cp331BlockError i=cp331BlockTable i := by\n  fin_cases i\n'+''.join(f'  · exact cp331_error_{i}\n' for i in range(k))
final+='\n'+opts+statement+'\n  unfold fastGap\n  rw [cp331_mass_checked,←cp331_sum_blocks]\n  simp_rw [cp331_block_table]\n'+f'  have h : (∑ i : Fin {k},cp331BlockTable i)={error} := by decide +kernel\n  rw [h]\n  decide +kernel'
assign('final',final)
s=s.replace('Q80B1',f'Q{q}B{b}').replace('q80_b1',f'q{q}_b{b}').replace('cp331','cp334').replace('CP331','CP334')
replace('range(10)]',f'range({k})]')
replace('len(extra)==12 and len(new)==11',f'len(extra)=={k+2} and len(new)=={k+1}')
replace('CP334 q80b1 Pos: 10 disjoint two-row blocks, 11 diagnostic modules, 12 diagnostic audit names;',f'CP334 q{q}b{b} Pos: {k} disjoint two-row blocks, {k+1} diagnostic modules, {k+2} diagnostic audit names;')
compile(s,'generated-cp334-pos','exec')
# Run the exact guarded transformation on the explicitly selected workspace.
sys.argv=['generated-cp334-pos',str(w)]
exec(compile(s,'generated-cp334-pos','exec'),{'__name__':'__main__'})
