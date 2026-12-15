import ast, collections, hashlib, json, re, sys, time, zipfile
from pathlib import Path
source=Path(sys.argv[1]);out=Path(sys.argv[2]);assert hashlib.sha256(source.read_bytes()).hexdigest()=='e7aecb3e7fca8b8ff61105c8205e8cd4ada5269345cda930293bb56c2f9c31ab'
rows=[]
with zipfile.ZipFile(source) as z:
 for path in z.namelist():
  if not re.fullmatch(r'cp433-clean-source/PathUAM/PathEvenFinite(?:Pilot|Cases\d+(?:Q\d+B[01])?)\.lean',path):continue
  s=z.read(path).decode();sectors=re.findall(r'^namespace (q\d+_b[01])\s*\n(.*?)^end \1\s*$',s,re.M|re.S)
  for name,body in sectors:
   def data(n):
    match=re.search(r'^def '+n+r'\s*:[^\n]+? := (!\[.*?)(?=^\S|\Z)',body,re.M|re.S);assert match,(name,n)
    # The generated literal may span lines; remove only Lean vector notation.
    return ast.literal_eval(match[1].replace('!','').strip())
   M,E,A,free,pivot,scale=(data(n) for n in ('M','E','A','free','pivot','scale'))
   m,d=len(M),len(M[0]);r,f=len(pivot),len(free)
   assert all(len(x)==d for x in M) and len(E)==r and all(len(x)==m for x in E) and len(A)==r and all(len(x)==f for x in A)
   assert sorted(free+pivot)==list(range(d)) and len(scale)==r
   es=[[(k,v) for k,v in enumerate(row) if v] for row in E]; ms=[[(k,v) for k,v in enumerate(row) if v] for row in M]
   # Dense work implied by the original full finite sums (not actual Lean reductions).
   dense_row=r*d*m;dense_basis=m*f*r
   # Sparse traversal accumulates only pairs of nonzero entries.
   sparse_row=0; sparse_basis=0
   for i,esrow in enumerate(es):
    accum=[0]*d
    for k,e in esrow:
     for j,v in ms[k]:accum[j]+=e*v;sparse_row+=1
    rhs=[scale[i]*(int(j==pivot[i])-sum(A[i][l] for l in range(f) if j==free[l])) for j in range(d)]
    assert accum==rhs and scale[i]!=0,(name,'row',i)
   for i,msrow in enumerate(ms):
    accum=[M[i][j] for j in free]
    for l,j in enumerate(pivot):
     v=M[i][j]
     if v:
      for k,a in enumerate(A[l]):
       if a:accum[k]+=v*a;sparse_basis+=1
    assert not any(accum),(name,'basis',i)
   rows.append(dict(sector=name,module=Path(path).stem,dimensions=[m,d,r,f],matrix_entries=m*d+r*m+r*f,nonzero_entries=sum(len(x) for x in ms)+sum(len(x) for x in es)+sum(v!=0 for row in A for v in row),dense_row_products=dense_row,dense_basis_products=dense_basis,sparse_row_products=sparse_row,sparse_basis_products=sparse_basis,source_sha256=hashlib.sha256(body.encode()).hexdigest()))
assert len(rows)==26 and len({r['sector'] for r in rows})==26,len(rows)
sums={k:sum(r[k] for r in rows) for k in ('matrix_entries','nonzero_entries','dense_row_products','dense_basis_products','sparse_row_products','sparse_basis_products')}
report={'status':'independent exact integer sparse arithmetic replay; not Lean certification, not measured Lean execution','source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'sectors':26,'totals':sums,'records':rows}
out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(sums));print(next(r for r in rows if r['sector']=='q130_b1'))
