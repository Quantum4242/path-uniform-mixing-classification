from pathlib import Path
import sys
p=Path(sys.argv[1])/'PathUAM'/'PathEvenCentral35Closure.lean'
s=p.read_text()
a='      exact ⟨restrict c g 0,remainder c g 0,hD,hsig5,'
assert s.count(a)==1
p.write_text(s.replace(a,a.replace('exact','refine')))
print('PASS use refine for remaining disjoint-support obligation')
