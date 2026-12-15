"""Build a shared topological polynomial DAG from the CP436 exact calculation.
This is a data generator, not a Lean proof; the Lean checker needs a semantic bridge.
"""
import json,runpy,sys
from pathlib import Path
from collections import Counter
src, old_report, output = map(Path,sys.argv[1:4])
sys.argv=[str(Path(__file__).with_name('cp436_polynomial.py')),str(src),str(old_report)]
g=runpy.run_path(sys.argv[0])
add,scale,mul,read,move = (g[k] for k in ('add','scale','mul','read','move'))
rows=g['rows']
nodes=[]; index={}
def visit(b,w,p):
    key=(b,w,p)
    if key in index:return index[key]
    constant=(0,); terms={}
    def edge(child,weight):
        if weight!=(0,):
            j=visit(b,*child)
            terms[j]=add(terms.get(j,(0,)),weight)
    if sum(p)>sum(w):pass
    elif not w:constant=(int(not p),)
    else:
        a=w[0]; tail=w[1:]
        if b and a==1:edge((tail,p),(1,))
        edge((tail,move(p,0,a)),(-2*len(p),2))
        for x,m in Counter(p).items():
            edge((tail,move(p,x,x+a)),(m,))
            edge((tail,move(p,x,abs(x-a))),(m,))
    i=len(nodes)
    v=constant
    for j,weight in terms.items():
        assert j<i
        v=add(v,mul(weight,tuple(nodes[j]['value'])))
    assert v==read(b,w,p),(key,v)
    nodes.append({'b':int(b),'word':w,'pattern':p,'constant':constant,'edges':sorted(terms.items()),'value':v})
    index[key]=i
    return i
words=((),(1,1),(1,1,1,1),(2,))
roots={}
for row in rows:
    b=bool(row['b']); p=tuple(row['pattern'])
    key=str((int(b),p))
    roots[key]=[visit(b,x+y,p) for x in words for y in words]
assert len(nodes)==g['read'].cache_info().currsize==817
assert len(roots)==36
# Independently check local equations and rank against emitted records.
for i,node in enumerate(nodes):
    v=tuple(node['constant'])
    for j,a in node['edges']:
        assert 0<=j<i and len(nodes[j]['word'])<len(node['word'])
        v=add(v,mul(tuple(a),tuple(nodes[j]['value'])))
    assert v==tuple(node['value'])
payload={'nodes':nodes,'roots':roots,'note':'Exact candidate data; not Lean certification or proof source.'}
output.write_text(json.dumps(payload,separators=(',',':')))
print('CP442 DAG DATA',json.dumps({'nodes':len(nodes),'edges':sum(len(n['edges']) for n in nodes),'roots':len(roots),'bytes':output.stat().st_size}))
