from pathlib import Path
import re,sys
w=Path(sys.argv[1])/'PathUAM'
edits={
'PathEvenActualZeroMask': [
("have H' := H.mul_left g","have H' := Nat.ModEq.mul_left' g H"),
('refine ⟨L,hI,by omega,?_⟩','have he : 2*(OddMoments.weight c:ℤ)=2*CentralMixed.baseline r s L.1.card L.2.card := hmass.symm.trans hW\n  refine ⟨L,hI,by omega,?_⟩')],
'PathEven385Selected': [('have he := large_block_exhausts','have he := ConductorBridge.large_block_exhausts')],
'PathEvenNoncentral35': [('  unfold rectangle\n  split <;> split <;> decide','  unfold rectangle\n  dsimp\n  split <;> split <;> decide')]
}
for name,changes in edits.items():
    p=w/(name+'.lean'); s=p.read_text(); t=s
    for a,b in changes:
        assert t.count(a)==1,(name,a,t.count(a))
        t=t.replace(a,b)
    assert re.findall(r'^#print axioms .+$',s,re.M)==re.findall(r'^#print axioms .+$',t,re.M)
    p.write_text(t)
    print('REPAIR',name)
