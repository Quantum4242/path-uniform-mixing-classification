"""Compute exact reverse dependency closure for the 26 same-name coefficient
replacements from the frozen source. This is a plan, not a certificate.
Never reuse frozen downstream oleans to certify an optimized build."""
import collections, hashlib, json, re, sys, zipfile
from pathlib import Path
source, output=map(Path,sys.argv[1:3])
pin='e7aecb3e7fca8b8ff61105c8205e8cd4ada5269345cda930293bb56c2f9c31ab'
assert hashlib.sha256(source.read_bytes()).hexdigest()==pin
with zipfile.ZipFile(source) as z:
    prefix='cp433-clean-source/'
    src={n[len(prefix):-5].replace('/','.'):z.read(n).decode()
         for n in z.namelist() if n.startswith(prefix) and n.endswith('.lean')}
    targets=z.read(prefix+'audit-targets.txt').decode().splitlines()
    inventory=z.read(prefix+'verification/original-inventory.json')
assert len(src)==1210 and len(targets)==9957
coeff={n for n in src if re.fullmatch(r'PathUAM\.PathEvenFiniteGapQ\d+B[01]Coeff',n)}
assert len(coeff)==26
deps={n:set(re.findall(r'^import\s+(\S+)',s,re.M))&src.keys() for n,s in src.items()}
reverse=collections.defaultdict(set)
for n,ds in deps.items():
    for d in ds:reverse[d].add(n)
affected=set(coeff); frontier=set(coeff)
while frontier:
    frontier=set().union(*(reverse[n] for n in frontier))-affected
    affected|=frontier
left=set(affected); batches=[]
while left:
    ready=sorted(n for n in left if not deps[n]&left)
    assert ready, 'cycle in affected source graph'
    batches.append(ready);left-=set(ready)
assert len(affected)==71
assert list(map(len,batches))==[26,26,9,5,1,1,1,1,1]
assert batches[-1]==['PathUAM']
stems={n.split('.')[-1] for n in affected}
assert len(stems)==len(affected)
affected_targets=[x for x in targets if x.split()[0] in stems]
assert len(affected_targets)==111
report={'status':'source-derived integration plan only; not certified',
        'source_sha256':pin,'original_inventory_sha256':hashlib.sha256(inventory).hexdigest(),
        'original_modules_excluding_root':len(src)-1,'changed_coeff_modules':26,
        'affected_including_root':len(affected),'downstream_including_root':len(affected-coeff),
        'topological_batches':batches,'affected_module_audit_targets':affected_targets,
        'full_original_module_audit_targets':len(targets),
        'unaffected_modules':sorted(src.keys()-affected),
        'requirements':['add the certified shared proof modules before compiling replacements',
          'compile same-name replacements and all affected downstream sources into a separate build',
          'never load stale original downstream oleans in that build',
          'keep original public theorem statements and target inventory',
          'perform separate complete fresh build and official independent acceptance']}
output.write_text(json.dumps(report,indent=2)+'\n')
print('CP457 affected',len(affected),'batches',list(map(len,batches)),'module audit targets',len(affected_targets))
