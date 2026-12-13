#!/usr/bin/env python3
"""Test the audit orchestrator with a synthetic compiler, never real Lean evidence."""
import json, os, subprocess, sys, tempfile
from pathlib import Path
verifier=Path(sys.argv[1]).resolve()
MOCK='''#!/usr/bin/env python3
import os, re, sys
from pathlib import Path
if '--version' in sys.argv:
    print('Lean (version 4.36.0, commit 611c117b)');sys.exit(0)
p=Path(sys.argv[-1]);out=Path(sys.argv[sys.argv.index('-o')+1]);mode=os.environ['AUDIT_TEST_MODE']
if mode=='fail' and p.stem=='A':sys.exit(1)
if not (mode=='missing_olean' and p.stem=='A'):out.write_text('synthetic test only')
for name in re.findall(r'^#print axioms (\\S+)$',p.read_text(),re.M):
    if mode=='missing_target' and name=='a':continue
    if mode=='root_missing' and name=='root':continue
    ax='unapproved_axiom' if mode=='extra_axiom' and name=='a' else 'propext, Classical.choice, Quot.sound'
    print(f"'{name}' depends on axioms: [{ax}]")
if mode=='mutate' and p.stem=='A':p.write_text(p.read_text()+'\\n-- mutated')
'''
for mode,allmode,ok,aggregate in [('pass',True,True,'passed'),('fail',True,False,'blocked'),('missing_olean',True,False,'blocked'),('missing_target',True,False,'blocked'),('extra_axiom',True,False,'blocked'),('root_missing',True,False,'failed'),('mutate',True,False,'passed'),('pass',False,False,'not_requested')]:
    with tempfile.TemporaryDirectory() as td:
        d=Path(td);(d/'PathUAM').mkdir();(d/'.lake').mkdir()
        (d/'PathUAM/A.lean').write_text('#print axioms a\n')
        (d/'PathUAM/B.lean').write_text('import PathUAM.A\n#print axioms b\n')
        (d/'PathUAM.lean').write_text('import PathUAM.A\nimport PathUAM.B\n#print axioms a\n#print axioms b\n#print axioms root\n')
        (d/'audit-targets.txt').write_text('A a\nB b\n')
        for f in ['lean-toolchain','lake-manifest.json','lakefile.toml']:(d/f).write_text('synthetic')
        mock=d/'mock-lean';mock.write_text(MOCK);mock.chmod(0o755)
        r=subprocess.run([sys.executable,str(verifier),'--lean',str(mock),'--jobs','2',*(['--all'] if allmode else ['--targets','A'])],cwd=d,env={**os.environ,'AUDIT_TEST_MODE':mode},capture_output=True,text=True)
        ledger=json.loads((d/'audit/certification-ledger.json').read_text())
        assert ledger['complete']==ok and ledger['aggregate']['status']==aggregate,(mode,r.stdout,r.stderr,ledger)
        assert (r.returncode==0)==(ok or not allmode),(mode,r.stdout,r.stderr)
        if aggregate=='blocked':assert ledger['modules']['B']['status']=='blocked'
        if mode=='mutate':assert not ledger['sources_unchanged']
        print(mode, 'all' if allmode else 'focused', 'PASS')
