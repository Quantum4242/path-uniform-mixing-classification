#!/usr/bin/env python3
"""CP383: export already audited development source from exact cache + final status.
No Lean invocation; not fresh certification. Require the exact cache restored from
a successful run and its terminal status.json, not a partial or invented ledger.
Use the pinned CP314 verifier helpers, without changing their integrity policy.
"""
import argparse, hashlib, json, re, runpy, shutil
from pathlib import Path

PIN = '88c21d6d7479744634df6c5695c49ec75c601e84'
def export(workspace, cache, status_file, verifier, out, modules):
    w, c, dst = map(Path, (workspace, cache, out))
    # Git blob identity, checked against the exact verifier file at checkout.
    raw = Path(verifier).read_bytes()
    verifier_blob = hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
    assert verifier_blob=='a7ba967a578e0be145b76eefc8df05f49cf6c08f', 'wrong verifier blob'
    helpers = runpy.run_path(str(verifier))
    digest, key, audit = (helpers[n] for n in ('digest','key','audit'))
    status = json.loads(Path(status_file).read_text())
    assert status and all(v['status']=='passed' for v in status.values()), 'require successful terminal closure'
    owners = {}
    for l in (w/'audit-targets.txt').read_text(encoding='utf-8-sig').splitlines():
        if not l.strip(): continue
        m,t = l.split()
        owners.setdefault(m,[]).append(t)
    done, visiting = {}, set()
    def check(m):
        if m in done: return done[m]
        assert m not in visiting, ('cycle',m)
        visiting.add(m)
        st = status[m]
        assert re.fullmatch(r'[0-9a-f]{64}',st['input_key'])
        ent = c/st['input_key']
        assert ent.is_dir() and not ent.is_symlink()
        mf = json.loads((ent/'manifest.json').read_text())
        ident = mf['identity']; files = mf['files']
        assert mf['exit']==0 and key(ident)==st['input_key'] and ident['module']==m
        p=w/'PathUAM'/(m+'.lean')
        assert digest(p)==ident['source'], ('source identity mismatch',m)
        wanted=sorted(owners[m])
        assert wanted and len(wanted)==len(set(wanted))
        assert ident['targets']==wanted and st['audited']==len(wanted)
        assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',p.read_text(),re.M)
        imports=set(re.findall(r'^import PathUAM\.(\w+)\s*$',p.read_text(encoding='utf-8-sig'),re.M))
        assert imports==set(ident['dependencies'])
        for d in sorted(imports):
            dm=check(d)
            assert ident['dependencies'][d]==[status[d]['input_key'],status[d]['artifact_identity']]
            assert dm['identity']['external']==ident['external']
        assert set(x.name for x in ent.iterdir())==set(files)|{'manifest.json'}
        assert m+'.olean' in files and 'audit.txt' in files
        for n,h in files.items():
            assert n=='audit.txt' or n==m+'.olean' or n.startswith(m+'.olean.') or n==m+'.ilean'
            f=ent/n
            assert f.is_file() and not f.is_symlink() and digest(f)==h
        assert key({n:h for n,h in files.items() if n!='audit.txt'})==st['artifact_identity']
        report=(ent/'audit.txt').read_text()
        got,rejected=audit(report.splitlines())
        assert sorted(got)==wanted and not rejected and 'sorryAx' not in report and 'declaration uses' not in report
        visiting.remove(m);done[m]=mf
        return mf
    assert modules and len(set(modules))==len(modules)
    for m in modules: check(m)
    assert not dst.exists()
    (dst/'PathUAM').mkdir(parents=True)
    (dst/'audit').mkdir()
    for m in modules:
        ent=c/status[m]['input_key']
        shutil.copyfile(w/'PathUAM'/(m+'.lean'),dst/'PathUAM'/(m+'.lean'))
        shutil.copyfile(ent/'audit.txt',dst/'audit'/(m+'.raw.txt'))
        shutil.copyfile(ent/'manifest.json',dst/'audit'/(m+'.manifest.json'))
    (dst/'audit'/'status.json').write_text(json.dumps({m:status[m] for m in modules},sort_keys=True,indent=2)+'\n')
    (dst/'export.json').write_text(json.dumps({'mode':'development-cache-export-only','verifier_commit':PIN,
      'verifier_blob':verifier_blob,'source_status_sha256':digest(Path(status_file)),
      'verified_dependency_units':len(done),'targets':{m:done[m]['identity'] for m in modules}},sort_keys=True,indent=2)+'\n')
    print('CP383 CACHE EXPORT ONLY',len(modules),'requested modules;',len(done),'dependency identities checked; no Lean invocation')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for n in ('workspace','cache','status','verifier','output'): p.add_argument(n)
    p.add_argument('modules',nargs='+')
    a=p.parse_args()
    export(a.workspace,a.cache,a.status,a.verifier,a.output,a.modules)
