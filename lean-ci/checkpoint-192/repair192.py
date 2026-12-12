from pathlib import Path
import re,sys
w=Path(sys.argv[1])/'PathUAM'
for name in ('PathEvenNoncentral35Coverage','PathEvenCentral35Actual'):
    p=w/(name+'.lean')
    s=p.read_text()
    t=(Path(__file__).parent/(name+'.lean')).read_text()
    assert re.findall(r'^#print axioms .+$',s,re.M)==re.findall(r'^#print axioms .+$',t,re.M)
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
    p.write_text(t)
    print('REPAIR',name)
