#!/usr/bin/env python3
"""Add durable, fresh-only slices to the CP298.8 verifier.

No Lean source, audit target, per-module kernel command, accepted axiom
policy, or final ledger checker is changed.  A checkpoint starts empty;
only outputs produced by the new fresh audit lineage can be resumed.
"""
from pathlib import Path
import ast,sys
src,dst=map(Path,sys.argv[1:])
s=src.read_text()
def patch(old,new):
    global s
    assert s.count(old)==1,old[:160]
    s=s.replace(old,new,1)
patch("import argparse, hashlib, json, os, re, subprocess, sys, tempfile",
      "import argparse, hashlib, json, os, re, subprocess, sys, tempfile, time")
patch("    args=parser.parse_args()",
"""    parser.add_argument('--slice-seconds',type=int,required=True)
    parser.add_argument('--lineage',required=True)
    args=parser.parse_args()
    if not args.all or args.slice_seconds<1: parser.error('fresh slices require --all and positive budget')""")
patch("    build=Path(tempfile.mkdtemp(prefix='fresh-',dir=Path('.lake'))).resolve()\n    (build/'PathUAM').mkdir();Path('audit').mkdir(exist_ok=True)\n    env=os.environ.copy();env['LEAN_PATH']=str(build)+os.pathsep+env.get('LEAN_PATH','')\n    status={}",
"""    checkpoint=Path('fresh-certification')
    build=(checkpoint/'build').resolve()
    state=checkpoint/'state.json'
    deadline=time.monotonic()+args.slice_seconds
    # Bind every checkpoint to the full source inventory, pinned toolchain,
    # original fresh-run lineage and verifier implementation.
    identity={'lineage':args.lineage,'sources':initial,'lean_version':version.strip(),
              'verifier_sha256':fingerprint(Path(__file__))}
    def inventory():
        return {str(p.resolve().relative_to(Path.cwd().resolve())):fingerprint(p) for d in (build,Path('audit'))
                for p in sorted(d.rglob('*')) if p.is_file()}
    if state.exists():
        saved=json.loads(state.read_text())
        assert saved['identity']==identity,'fresh checkpoint identity mismatch'
        assert saved['files']==inventory(),'fresh checkpoint output mismatch'
        status=saved['status']
        assert set(status)<=set(sources) and all(v['status']=='passed' for v in status.values())
        assert {p.stem for p in (build/'PathUAM').glob('*.olean')}==set(status)
        for n,v in status.items():
            assert deps[n]<=status.keys()
            assert v['source_sha256']==initial[str(sources[n])]
            assert v['exit']==0 and not v['rejected']
            raw=(Path('audit')/(n+'.raw.txt')).read_text()
            got,rejected=audit(raw.splitlines())
            assert 'sorryAx' not in raw and 'declaration uses' not in raw
            assert not rejected and sorted(got)==sorted(expected[n])==v['accepted_targets']
            assert v['audited']==v['expected']==len(got)
        print('FRESH LINEAGE RESUME',args.lineage,len(status),'verified modules',flush=True)
    else:
        assert not checkpoint.exists(),'uncommitted checkpoint present'
        assert not Path('.dev-cache').exists(),'old development cache forbidden'
        assert not Path('audit').exists() or not any(Path('audit').iterdir()),'initial audit not empty'
        (build/'PathUAM').mkdir(parents=True);Path('audit').mkdir(exist_ok=True)
        status={}
        print('FRESH LINEAGE START EMPTY',args.lineage,flush=True)
    env=os.environ.copy();env['LEAN_PATH']=str(build)+os.pathsep+env.get('LEAN_PATH','')
    def save_checkpoint():
        assert initial=={n:fingerprint(p) for n,p in sorted(tracked.items())}
        assert all(v['status']=='passed' for v in status.values())
        payload={'identity':identity,'status':status,'files':inventory()}
        tmp=state.with_suffix('.tmp')
        tmp.write_text(json.dumps(payload,sort_keys=True),encoding='utf-8')
        tmp.replace(state)
        print('FRESH CHECKPOINT',len(status),'/',len(sources),'lineage',args.lineage,flush=True)""")
patch("    pending=set(selected)\n    running={}","    pending=set(selected)-set(status)\n    running={}")
patch("            for n in ready:\n                blocked=",
"""            for n in ready:
                if time.monotonic()>=deadline: break
                blocked=""")
patch("            elif pending and not any(deps[n]<=status.keys() for n in pending):",
"""            elif pending and time.monotonic()>=deadline:
                break
            elif pending and not any(deps[n]<=status.keys() for n in pending):""")
patch("    assert set(status)==selected\n",
"""    if set(status)!=selected:
        if any(v['status']!='passed' for v in status.values()): return 1
        save_checkpoint()
        return 0
    assert set(status)==selected
""")
patch("    aggregate={'status':'not_requested'}",
"""    # Persist a completed module inventory before the potentially expensive
    # aggregate phase.  A subsequent invocation performs the root audit.
    if modules_ok and not (state.exists() and set(json.loads(state.read_text())['status'])==selected):
        save_checkpoint()
        return 0
    aggregate={'status':'not_requested'}""")
# The root audit writes new files only after every module has passed.
# A completed ledger is final; no subsequent slice may attempt to resume
# the pre-root checkpoint (the workflow checks ledger.complete first).
ast.parse(s)
dst.write_text(s)
print('CP421 fresh-only slice overlay syntax checked')
