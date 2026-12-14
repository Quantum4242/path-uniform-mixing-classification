#!/usr/bin/env python3
"""CP359: independently check the CP298.8 all-fresh audit ledger.
Run only AFTER the actual no-project-cache --all verifier. This checker does
not compile Lean and does not establish runner provenance by itself.
"""
from pathlib import Path
import argparse, hashlib, json, re
from collections import Counter
def require(condition, message):
    if not condition:
        raise SystemExit(str(message))
def unique(xs, label):
    require(len(xs) == len(set(xs)), ('duplicate', label))
    return set(xs)
def check(workspace, original, ledger):
    w=Path(workspace)
    d=w/'PathUAM'
    orig=json.loads(Path(original).read_text())
    report=json.loads(Path(ledger).read_text())
    original_names=unique(orig['module_targets'],'original module targets')
    original_root=unique(orig['root_targets'],'original root targets')
    require(orig['module_count']==365 and len(original_names)==8552 and len(original_root)==8579,'original inventory')
    require(set(orig['owners'])==original_names and len(set(orig['owners'].values()))==365,'original owner inventory')
    require(original_root-original_names==set(orig['root_extra_targets']),'original extra targets')
    sources={p.stem:p for p in d.glob('*.lean')}
    rows=[line.split() for line in (w/'audit-targets.txt').read_text(encoding='utf-8-sig').splitlines() if line.strip()]
    require(all(len(x)==2 for x in rows),'malformed audit rows')
    actual=unique([t for _,t in rows],'actual module targets')
    require(original_names<=actual,'missing original named declaration')
    expected={n:set() for n in sources}
    for n,t in rows:
        require(n in expected,('missing source owner',n))
        expected[n].add(t)
    require(all(expected.values()),'empty audit owner')
    root=(w/'PathUAM.lean').read_text(encoding='utf-8-sig')
    rootnames=unique(re.findall(r'^#print axioms (\S+)[ \t]*$',root,re.M),'actual root targets')
    imports=unique(re.findall(r'^import PathUAM\.(\w+)[ \t]*$',root,re.M),'root imports')
    require(imports==set(sources),'root module imports')
    require(rootnames==original_root|(actual-original_names),'root projection')
    require(report['mode']=='all' and report['complete'] is True and report['sources_unchanged'] is True,'incomplete all audit')
    require(re.search(r'\b4\.36\.0\b',report['lean_version']) is not None,'Lean version')
    require((report['module_count'],report['module_target_count'],report['root_target_count'])==(len(sources),len(actual),len(rootnames)),'ledger totals')
    tracked=[*sources.values(),*[w/n for n in ('PathUAM.lean','audit-targets.txt','lean-toolchain','lake-manifest.json','lakefile.toml')]]
    hashes={str(p.relative_to(w)):hashlib.sha256(p.read_bytes()).hexdigest() for p in tracked}
    require(report['source_sha256']==hashes,'workspace source hashes differ from fresh audit')
    require(set(report['modules'])==set(sources),'ledger module coverage')
    def result(meta, names, source, label):
        require(meta['status']=='passed' and meta['exit']==0 and meta['audited']==meta['expected']==len(names),('failed audit',label))
        require(not meta['rejected'],('nonstandard axioms',label))
        require(unique(meta['accepted_targets'],label)==names,('named audit mismatch',label))
        require(meta['source_sha256']==hashes[source],('module source identity',label))
    for n,names in expected.items():
        result(report['modules'][n],names,'PathUAM/'+n+'.lean',n)
    result(report['aggregate'],rootnames,'PathUAM.lean','aggregate')
    print(json.dumps({'original_module_targets':len(original_names),'original_root_targets':len(original_root),'actual_units':len(sources),'diagnostic_targets':len(actual-original_names),'actual_module_targets':len(actual),'actual_root_targets':len(rootnames),'ledger_sha256':hashlib.sha256(Path(ledger).read_bytes()).hexdigest(),'projection':'passed'},sort_keys=True))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('workspace');p.add_argument('original_inventory');p.add_argument('certification_ledger')
    a=p.parse_args()
    check(a.workspace,a.original_inventory,a.certification_ledger)
