#!/usr/bin/env python3
"""CP365: stage two original q140 readouts; no Lean certification is claimed.
Inputs: assembled finite Cases3 source, original CP257 grid Cases3 source,
and an empty output directory. Never modifies certified inputs or audit inventory.
CP362 parent fa712a1722388c94e5ecaa279422fa8937288213.
Historical original coverage remains 8531/8552. q140b0 run 49276600442
slice2, Grid Cases2 run 49275452255 slice5, early Grid Cases3 run
49271835616 slice7. Wait for actual q140b0 evidence before submission.
Fixture staging and parity rejection tested locally, not Lean compilation.
"""
from pathlib import Path
import re, sys, hashlib

def prepare(finite, grid):
    ns='PathUAM.EvenFiniteInteger.Certificates'
    gns='PathUAM.GridPathReadout.FiniteEven'
    block,=re.findall(r'^namespace q140\n[\s\S]*?^end q140[ \t]*\n', finite,re.M)
    assert finite.count('#print axioms '+ns+'.q140.uniform')==1
    assert 'theorem uniform : Walk.UniformAverageMixing 139 := by' in block
    for side,b in [('false',1),('true',0)]:
        assert f'| {side} => PathUAM.EvenFinitePrune.Concrete.q140_b{b}.R' in block
    pat=r'(?m)^    · exact (q140_b[01]\.positive_gap)$'
    assert re.findall(pat,block)==['q140_b1.positive_gap','q140_b0.positive_gap']
    pair,n=re.subn(pat,r'    · simp only [R]\n      exact \1',block)
    assert n==2
    pair=('import PathUAM.PathEvenFiniteGapQ140B0\nimport PathUAM.PathEvenFiniteGapQ140B1\n\n'
          'noncomputable section\nopen scoped BigOperators\nnamespace '+ns+'\n'
          'open EvenSectorFourier EvenGlobalCover EvenParity\nattribute [local irreducible] finiteGap\n\n'
          +pair+'\nend '+ns+'\n#print axioms '+ns+'.q140.uniform\n')
    block,=re.findall(r'^theorem q140_grid [\s\S]*?(?=^end PathUAM\.GridPathReadout\.FiniteEven)',grid,re.M)
    assert grid.count('#print axioms '+gns+'.q140_grid')==1
    assert 'UniformGridMixing 139 (69*(69+1)+1) t0 δ := by' in block
    pat=r'(?m)^    · exact (PathUAM\.EvenFiniteInteger\.Certificates\.q140_b[01]\.positive_gap)$'
    assert re.findall(pat,block)==[ns+'.q140_b1.positive_gap',ns+'.q140_b0.positive_gap']
    g,n=re.subn(pat,r'    · simp only [PathUAM.EvenFiniteInteger.Certificates.q140.R]\n      exact \1',block)
    assert n==2
    g=('import PathUAM.PathGridFiniteEven\nimport PathUAM.PathEvenFiniteGapQ140Pair\n\n'
       'noncomputable section\nnamespace '+gns+'\n'
       'attribute [local irreducible] PathUAM.EvenSectorFourier.finiteGap\n'
       'set_option maxHeartbeats 3000000\nset_option maxRecDepth 8192\n\n'+g+
       'end '+gns+'\n#print axioms '+gns+'.q140_grid\n')
    outputs={'PathEvenFiniteGapQ140Pair.lean':(pair,ns+'.q140.uniform'),
             'PathGridFiniteEvenCases3Late.lean':(g,gns+'.q140_grid')}
    for name,(s,target) in outputs.items():
        assert re.findall(r'^#print axioms (\S+)[ \t]*$',s,re.M)==[target],name
        assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',s,re.M),name
    return outputs

def main():
    f,g,o=map(Path,sys.argv[1:]); out=prepare(f.read_text(encoding='utf-8-sig'),g.read_text(encoding='utf-8-sig'))
    o.mkdir(parents=True,exist_ok=True);assert not any(o.iterdir()),'output must be empty'
    for name,(s,target) in out.items():
        raw=s.encode();(o/name).write_bytes(raw)
        print(name,target,hashlib.sha256(raw).hexdigest())
if __name__=='__main__': main()
