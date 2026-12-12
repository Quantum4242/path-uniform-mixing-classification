from pathlib import Path
import re,sys
w=Path(sys.argv[1])/'PathUAM'
edits={
'PathEvenLargeSymTransport': [('have hpos : 0<|K|','have hpos : 0 < |K|'),('have h2 : 2≤|K|','have h2 : 2 ≤ |K|')],
'PathEvenLargePhysicalCount': [('open EvenParity EvenProjective Localization CosetArrayTransport','open EvenParity EvenProjective EvenBlockLocalization Localization CosetArrayTransport'),('Finset.mem_univ _,hi ▸ hj','Finset.mem_univ _,by rw [hi]; exact hj')]
}
for name,changes in edits.items():
    p=w/(name+'.lean'); s=p.read_text(); t=s
    for a,b in changes:
        assert t.count(a)==1,(name,a,t.count(a))
        t=t.replace(a,b)
    assert re.findall(r'^#print axioms .+$',s,re.M)==re.findall(r'^#print axioms .+$',t,re.M)
    p.write_text(t)
    print('REPAIR',name)
