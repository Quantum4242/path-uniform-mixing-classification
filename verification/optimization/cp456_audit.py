"""Audit actual same-name replacement candidates, not a second copy of the 367
proofs. Preserve frozen production imports and reject any transitive dependency
on a frozen Coeff proof. Save the exact audited source and independently
record successful modules. Do not modify the original source or build."""
import hashlib,json,os,re,subprocess,sys,time
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

w, candidates, evidence = map(lambda p: Path(p).resolve(),sys.argv[1:4])
manifest=json.loads((candidates/'replacement-manifest.json').read_text())
assert manifest['modules']==26 and manifest['keys']==367
records=manifest['records']
frozen=w/'fresh-certification/build'
out=evidence/'replacement-build/PathUAM'
out.mkdir(parents=True,exist_ok=True)
srcroot=evidence/'audited-source'
(srcroot/'PathUAM').mkdir(parents=True,exist_ok=True)
allowed={'propext','Classical.choice','Quot.sound'}
coeffmods={'PathUAM.'+Path(x['file']).stem for x in records}
sha=lambda s: hashlib.sha256(s.encode()).hexdigest()
imp=lambda s: re.findall(r'^import\s+(\S+)',s,re.M)
def closure(m, seen):
    if m in seen:return
    seen.add(m)
    f=w/(m.replace('.','/')+'.lean')
    if f.is_file():
        for d in imp(f.read_text()): closure(d,seen)
def preflight(row):
    name=row['file']; original=(w/'PathUAM'/name).read_text()
    candidate=(candidates/name).read_text()
    assert sha(original)==row['original_sha256'] and sha(candidate)==row['candidate_sha256']
    deps=set()
    for d in imp(original): closure(d,deps)
    assert not (deps & coeffmods),(name,'original coeff dependency',deps & coeffmods)
    imports=imp(original)
    missing=[d for d in imports if not (frozen/(d.replace('.','/')+'.olean')).is_file()]
    names=re.findall(r'^private theorem (cp294Key\d+)\b',candidate,re.M)
    assert len(names)==row['keys'] and len(set(names))==len(names)
    ns=re.findall(r'^namespace (q\d+_b[01])$',candidate,re.M)
    assert len(ns)==1
    pos=candidate.index('\nend '+ns[0]+'\n')
    audited=candidate[:pos]+'\n'+'\n'.join('#print axioms '+n for n in names)+'\n'+candidate[pos:]
    # The only change is non-semantic reporting commands inside the original namespace.
    assert audited.replace('\n'+'\n'.join('#print axioms '+n for n in names)+'\n','',1)==candidate
    (srcroot/'PathUAM'/name).write_text(audited)
    return names,ns[0],missing

prepared=[(row,*preflight(row)) for row in records]
deadline=time.monotonic()+27*60

def audit(item):
    row,names,ns,missing=item
    f=row['file']; module=Path(f).stem; dest=out/(module+'.olean')
    result={'module':module,'count':len(names),'public':1,'status':'not_started'}
    if missing:
        result.update(status='missing_base_dependencies',missing=missing);return result
    if time.monotonic()>deadline:
        result.update(status='deferred_resource_limit');return result
    logpath=evidence/(module+'.log')
    try:
        with logpath.open('w') as log:
            p=subprocess.run(['lake','env','lean','-j1','--root='+str(srcroot),'-o',str(dest),str(srcroot/'PathUAM'/f)],cwd=w,stdout=log,stderr=subprocess.STDOUT,timeout=300)
        s=logpath.read_text()
        found=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s)
        actual=[name.split('.')[-1] for name,_ in found]
        public='PathUAM.EvenFiniteInteger.Certificates.'+ns+'.checked_coefficients'
        ok=(p.returncode==0 and len(found)==len(names)+1 and set(actual)==set(names+['checked_coefficients'])
            and public in [n for n,_ in found] and 'sorryAx' not in s
            and all({x.strip() for x in a.split(',') if x.strip()}<=allowed for _,a in found))
        result['status']='accepted' if ok else 'failed'
    except subprocess.TimeoutExpired:
        result['status']='timeout'
    if result['status']!='accepted':dest.unlink(missing_ok=True)
    else:
        result['olean_sha256']=hashlib.sha256(dest.read_bytes()).hexdigest()
    return result

results=[]
# One small ready sector first: catch a common interface error before parallelizing.
ordered=sorted(prepared,key=lambda x:(bool(x[3]),x[0]['keys'],x[0]['file']))
def save(row):
    results.append(row)
    (evidence/'sector-results.json').write_text(json.dumps(results,indent=2))
    print('CP456 SECTOR',row['module'],row['count'],row['status'],flush=True)
if ordered:
    first=audit(ordered[0]);save(first)
    if first['status']=='accepted':
        with ThreadPoolExecutor(max_workers=2) as pool:
            for i in range(1,len(ordered),2):
                batch=list(pool.map(audit,ordered[i:i+2]))
                for row in batch:save(row)
                if any(row['status']=='failed' for row in batch):break
print('CP456 ACCEPTED',sum(x['count'] for x in results if x['status']=='accepted'),'/367',
      'PUBLIC',sum(x['public'] for x in results if x['status']=='accepted'),'/26',flush=True)
if len(results)!=26 or any(x['status']!='accepted' for x in results):raise SystemExit(1)
