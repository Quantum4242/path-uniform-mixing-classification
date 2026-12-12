#!/usr/bin/env python3
"""Restore the byte-exact checkpoint130 source increment and checkpoint131 module."""
from pathlib import Path
import argparse, hashlib, io, tarfile, re, subprocess, sys, shutil
p=argparse.ArgumentParser()
p.add_argument('destination',type=Path)
p.add_argument('--workspace',type=Path)
p.add_argument('--base-modules',type=int,default=125)
p.add_argument('--base-module-audits',type=int,default=848)
p.add_argument('--base-aggregate-audits',type=int,default=875)
a=p.parse_args(); here=Path(__file__).resolve().parent; dest=a.destination.resolve()
parts=[here/f'sources.tar.xz.part{i:02d}' for i in range(5)]
raw=b''.join(f.read_bytes() for f in parts)
assert len(raw)==12528 and hashlib.sha256(raw).hexdigest()=='f548e2c0944a3e566e2065832eaa0075ae55ea24ff126053761eed166f42e3b4'
assert not dest.exists() or not any(dest.iterdir()), 'destination must be empty'
dest.mkdir(parents=True,exist_ok=True)
with tarfile.open(fileobj=io.BytesIO(raw),mode='r:xz') as f: f.extractall(dest,filter='data')
extra=here/'PathEvenSignedCost.lean'
s=extra.read_text(encoding='utf-8'); ts=re.findall(r'^#print axioms (\S+)\s*$',s,re.M)
assert len(ts)==7 and len(set(ts))==7 and all(t.startswith('PathUAM.EvenSignedCost.') for t in ts)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',s,re.M)
if a.workspace:
    w=a.workspace.resolve()
    subprocess.run([sys.executable,str(dest/'merge_incremental.py'),str(w),'--base-modules',str(a.base_modules),'--base-module-audits',str(a.base_module_audits),'--base-aggregate-audits',str(a.base_aggregate_audits)],check=True)
    module=w/'PathUAM'/extra.name; assert not module.exists()
    root=w/'PathUAM.lean'; audit=w/'audit-targets.txt'
    r=root.read_text(); lines=audit.read_text().splitlines()
    assert len(lines)==a.base_module_audits+38
    assert not set(ts)&set(re.findall(r'^#print axioms (\S+)\s*$',r,re.M))
    imps=list(re.finditer(r'^import PathUAM\.\w+[ \t]*$',r,re.M)); assert len(imps)==a.base_modules+4
    pos=imps[-1].end(); r=r[:pos]+'\nimport PathUAM.PathEvenSignedCost'+r[pos:]
    r=r.rstrip()+'\n\n'+'\n'.join('#print axioms '+t for t in ts)+'\n'
    lines += ['PathEvenSignedCost '+t for t in ts]
    assert len(re.findall(r'^#print axioms (\S+)\s*$',r,re.M))==a.base_aggregate_audits+45
    assert len(lines)==a.base_module_audits+45
    shutil.copyfile(extra,module); root.write_text(r); audit.write_text('\n'.join(lines)+'\n')
    print(f'PASS assembled {a.base_modules+5} modules / {a.base_module_audits+45} module audits / {a.base_aggregate_audits+45} aggregate audits')
shutil.copyfile(extra,dest/'PathUAM'/extra.name)
print('PASS byte-exact restoration of 5 candidate modules and original verification scripts')
