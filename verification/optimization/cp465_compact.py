"""Change only the support-set representation of the accepted CP464 sample."""
import hashlib,json,re,sys,zipfile
from pathlib import Path
zpath,out=map(Path,sys.argv[1:3]);assert hashlib.sha256(zpath.read_bytes()).hexdigest()=='4564c0a4441a31883ae36d9f4fc41bcc795962c8feccd180490a2073c3d61ca3'
with zipfile.ZipFile(zpath) as z:
    result=json.loads(z.read('results.json'))
    assert all(result[n]['accepted'] for n in ('Sparse','Dense'))
    for n in ('Sparse','Dense'):
        assert hashlib.sha256(z.read('CP464'+n+'.olean')).hexdigest()==result[n]['olean_sha256']
    s=z.read('CP464Sparse.lean').decode()
    for n in ('Sparse','Dense'):
        log=z.read(n+'.log').decode();a=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
        assert len(a)==result[n]['audited'] and all({v.strip() for v in ax.split(',') if v.strip()}<={'propext','Classical.choice','Quot.sound'} for _,ax in a)
for name,m,n,total in [('rowSupport',24,96,213),('basisSupport',96,24,260)]:
    p=re.compile(r'^def '+name+r' : Fin '+str(m)+r' → Finset \(Fin '+str(n)+r'\) := !\[(.*)\]$',re.M)
    match=p.search(s);assert match,name
    tokens=re.findall(r'\{[^}]*\}|∅',match[1]);assert ','.join(tokens)==match[1] and len(tokens)==m
    rows=[[] if x=='∅' else list(map(int,x[1:-1].split(','))) for x in tokens]
    assert sum(map(len,rows))==total and all(len(row)==len(set(row)) and all(0<=i<n for i in row) for row in rows)
    arr='#['+','.join('['+','.join(map(str,row))+']' for row in rows)+']'
    replacement=f'def {name} (i : Fin {m}) : Finset (Fin {n}) :=\n  (({arr} : Array (List (Fin {n})))[i.val]!).toFinset'
    s=s[:match.start()]+replacement+s[match.end():]
s=s.replace('CP464Sparse','CP465Compact')
out.mkdir(parents=True,exist_ok=True);(out/'CP465Compact.lean').write_text(s)
print('CP465 compact source',len(s.encode()),'bytes; 473 support indices unchanged')
