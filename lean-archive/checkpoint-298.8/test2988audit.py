#!/usr/bin/env python3
"""Test the final verifier's orchestration with a mock Lean executable.
The mock is ONLY for testing Python control flow, never for proof certification.
"""
from pathlib import Path
import json, os, subprocess, sys, tempfile
here=Path(__file__).resolve().parent
repo=here.parent.parent
mock=r'''#!/usr/bin/env python3
import os,re,sys
from pathlib import Path
if '--version' in sys.argv:
    print('Lean (version 4.36.0, commit 611c117b, Release)')
    sys.exit(0)
src=Path(sys.argv[-1])
mode=os.environ['MOCK_CASE']
if (mode=='module_fail' and src.stem=='A') or (mode=='root_fail' and src.stem=='PathUAM'):
    print('error: deliberately simulated failure');sys.exit(1)
out=Path(sys.argv[sys.argv.index('-o')+1])
if not (mode=='missing_output' and src.stem=='A'):
    out.write_bytes(b'NOT A REAL LEAN OBJECT')
for name in re.findall(r'^#print axioms (\S+)',src.read_text(),re.M):
    if mode=='foreign_axiom' and src.stem=='A':
        print(f"'{name}' depends on axioms: [untrusted.test]")
    else:
        print(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]")
if mode=='source_changed' and src.stem=='A':
    root=Path('PathUAM.lean')
    root.write_text(root.read_text()+'\n-- test mutation\n')
'''
with tempfile.TemporaryDirectory() as td:
    top=Path(td)
    verifier=top/'verify_full.py'
    subprocess.run([sys.executable,str(here/'extend2988audit.py'),
        str(repo/'lean-ci/checkpoint-204/verify_focused.py'),str(verifier)],check=True)
    lean=top/'mock-lean';lean.write_text(mock);lean.chmod(0o755)
    for mode in ('pass','module_fail','root_fail','foreign_axiom','missing_output','source_changed','focused','duplicate'):
        w=top/mode;d=w/'PathUAM';d.mkdir(parents=True);(w/'.lake').mkdir()
        (d/'A.lean').write_text('#print axioms A.t\n')
        (d/'B.lean').write_text('import PathUAM.A\n#print axioms B.t\n')
        (w/'PathUAM.lean').write_text('import PathUAM.A\nimport PathUAM.B\n#print axioms A.t\n#print axioms B.t\n#print axioms Root.t\n')
        (w/'audit-targets.txt').write_text('A A.t\nB '+('A.t' if mode=='duplicate' else 'B.t')+'\n')
        for name in ('lean-toolchain','lake-manifest.json','lakefile.toml'):
            (w/name).write_text('mock fixture only\n')
        env=dict(os.environ,MOCK_CASE=mode)
        args=['--targets','A'] if mode=='focused' else ['--all']
        p=subprocess.run([sys.executable,str(verifier),'--lean',str(lean),'--jobs','1','--timeout','10',*args],cwd=w,env=env,text=True,capture_output=True)
        print(mode,p.returncode,p.stdout.strip(),p.stderr.strip(),flush=True)
        if mode=='duplicate':
            assert p.returncode and 'Duplicate named targets' in p.stderr
            assert not (w/'audit/certification-ledger.json').exists()
            continue
        ledger=json.loads((w/'audit/certification-ledger.json').read_text())
        assert ledger['complete']==(mode=='pass'),(mode,ledger)
        assert (p.returncode==0)==(mode in ('pass','focused'))
        if mode in ('module_fail','foreign_axiom','missing_output'):
            assert ledger['modules']['A']['status']=='failed'
            assert ledger['modules']['B']['status']=='blocked'
            assert ledger['aggregate']['status']=='blocked'
        if mode=='root_fail':assert ledger['aggregate']['status']=='failed'
        if mode=='source_changed':assert not ledger['sources_unchanged']
        if mode=='focused':assert ledger['aggregate']['status']=='not_requested'
        if mode=='pass':
            assert ledger['module_target_count']==2 and ledger['root_target_count']==3
            assert ledger['aggregate']['accepted_targets']==['A.t','B.t','Root.t']
print('PASS 8/8 mock orchestration scenarios; absolutely no Lean kernel certification',flush=True)
