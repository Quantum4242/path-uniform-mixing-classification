#!/usr/bin/env python3
"""Apply a guarded aggregate-audit extension to the existing CP158 verifier.

Run with the path to the original verifier and the output path.
No Lean source, theorem, or audit inventory is modified.
"""
from pathlib import Path
import sys,hashlib,ast
src,dst=map(Path,sys.argv[1:])
raw=src.read_bytes()
# Check the actual Git blob identity before applying the overlay.
assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()=="2c5541ef9b96c1791652d9ae0ff6e8f53b694e10", 'unexpected CP158 verifier blob'
s=raw.decode('utf-8')
patches=[
  [
    "    parser.add_argument('--targets',nargs='+',required=True)\n    args=parser.parse_args()",
    "    group=parser.add_mutually_exclusive_group(required=True)\n    group.add_argument('--targets',nargs='+')\n    group.add_argument('--all',action='store_true',help='audit all modules and then the aggregate root')\n    args=parser.parse_args()"
  ],
  [
    "    build=Path(tempfile.mkdtemp(prefix='fresh-',dir=Path('.lake'))).resolve()",
    "    all_names=[t for ts in expected.values() for t in ts]\n    if len(all_names)!=len(set(all_names)): raise SystemExit('Duplicate named targets across modules')\n    fingerprint=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()\n    tracked={str(p):p for p in [*sources.values(),root,Path('audit-targets.txt'),Path('lean-toolchain'),Path('lake-manifest.json'),Path('lakefile.toml')]}\n    initial={n:fingerprint(p) for n,p in sorted(tracked.items())}\n    build=Path(tempfile.mkdtemp(prefix='fresh-',dir=Path('.lake'))).resolve()"
  ],
  [
    "    todo=list(args.targets)\n",
    "    todo=list(sources) if args.all else list(args.targets)\n"
  ],
  [
    "    print('FOCUSED AUDIT',len(selected),'of',len(sources),'modules; no aggregate certification',flush=True)",
    "    print('FULL MODULE AUDIT' if args.all else 'FOCUSED AUDIT',len(selected),'of',len(sources),'modules',flush=True)"
  ],
  [
    "        return {'status':'passed' if passed else 'failed','exit':code,'audited':len(got),'expected':len(wanted),'rejected':rejected}",
    "        return {'status':'passed' if passed else 'failed','exit':code,'audited':len(got),'expected':len(wanted),'rejected':rejected,'source_sha256':fingerprint(p),'accepted_targets':sorted(got)}"
  ],
  [
    "    return 0 if all(v['status']=='passed' for v in status.values()) else 1\n",
    "    modules_ok=all(v['status']=='passed' for v in status.values())\n    aggregate={'status':'not_requested'}\n    if args.all:\n        assert selected==set(sources)\n        if modules_ok:\n            aggregate=compile_file('PathUAM',root,build/'PathUAM.olean',root_targets)\n        else:\n            aggregate={'status':'blocked','dependencies':sorted(n for n,v in status.items() if v['status']!='passed')}\n    unchanged=initial=={n:fingerprint(p) for n,p in sorted(tracked.items())}\n    ledger={'lean_version':version.strip(),'mode':'all' if args.all else 'focused',\n        'source_sha256':initial,'sources_unchanged':unchanged,\n        'module_count':len(sources),'module_target_count':len(all_names),\n        'root_target_count':len(root_targets),'modules':status,'aggregate':aggregate,\n        'complete':bool(args.all and modules_ok and unchanged and aggregate['status']=='passed')}\n    Path('audit/certification-ledger.json').write_text(json.dumps(ledger,indent=2,sort_keys=True),encoding='utf-8')\n    print('AGGREGATE RESULT',aggregate['status'],'sources unchanged',unchanged,flush=True)\n    return 0 if modules_ok and unchanged and (not args.all or ledger['complete']) else 1\n"
  ]
]
for old,new in patches:
    assert s.count(old)==1,old[:100]
    s=s.replace(old,new)
ast.parse(s)
dst.write_text(s,encoding='utf-8')
print('CP285 full audit extension syntax checked; no Lean certification yet')
