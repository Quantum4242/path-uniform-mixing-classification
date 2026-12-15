import ast,collections,hashlib,json,re,sys,zipfile
from pathlib import Path
w,artifact,out=map(Path,sys.argv[1:4]);out.mkdir(parents=True,exist_ok=True)
assert hashlib.sha256(artifact.read_bytes()).hexdigest()=='cfe38c16d62c44b9051e52e45c7af4c767a693bdfef0bc448cc1246e04cb4ead'
with zipfile.ZipFile(artifact) as z:
    rs=json.loads(z.read('results.json'));v=rs['Core'];assert v['accepted'] and v['exit']==0 and v['audited']==9
    b=z.read('CP470Core.olean');assert hashlib.sha256(b).hexdigest()==v['olean_sha256']=='1a567cb78611c7b22ec69e55215f4aa87b092c701ba3c488d9de3c6720883c00'
    log=z.read('Core.log').decode();targets=json.loads(z.read('targets.json'))['Core'];a=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
    assert len(a)==9 and {n for n,_ in a}==set(targets) and all({x.strip() for x in ax.split(',') if x.strip()}<={'propext','Classical.choice','Quot.sound'} for _,ax in a)
    (out/'CP470Core.olean').write_bytes(b);template=z.read('CP470Sector.lean').decode()
def poly(s):
    s=re.sub(r'[()\s]','',s).replace('+-','-');s=s if s[0] in '+-' else '+'+s
    pieces=re.findall(r'([+-])([^+-]+)',s);assert ''.join(a+b for a,b in pieces)==s
    p=collections.Counter()
    for sign,t in pieces:
        if re.fullmatch(r'\d+',t):i,c=0,int(t)
        else:
            m=re.fullmatch(r'(?:(\d+)\*)?X(?:\^(\d+))?',t);assert m,t
            c,i=int(m[1] or 1),int(m[2] or 1)
        p[i]+=c if sign=='+' else -c
    return {k:v for k,v in p.items() if v}
def terms(p):return '['+','.join(f'({k},{v})' for k,v in sorted(p.items()))+']'
cyc=(w/'PathUAM/PathEvenFiniteCyclotomic.lean').read_text()
manifest={}
for short,ns,mode in [('Q112B1','q112_b1','Insert'),('Q140B1','q140_b1','Merge')]:
    p=w/'PathUAM'/f'PathEvenFiniteCases3{short}.lean';s=p.read_text()
    h=re.search(r'^theorem column_certificate\s*:\s*∀ j : Fin \(sectorSize (\d+) (true|false)\),',s,re.M);m,odd=int(h[1]),h[2];N=4*(m+1)
    M=ast.literal_eval(re.search(r'^def M\s*:[^\n]+? := (!\[.*?)(?=^\S|\Z)',s,re.M|re.S)[1].replace('!','').strip());r,d=len(M),len(M[0]);assert all(len(row)==d for row in M)
    phi=poly(re.search(r'^theorem cyc_'+str(N)+r' : cyclotomic '+str(N)+r' ℚ = (.*?) := by',cyc,re.M)[1])
    qs=re.findall(r'^private def quotientCol(\d+) : ℚ\[X\] := (.*)$',s,re.M);assert [int(i) for i,_ in qs]==list(range(d));Q=[poly(t) for _,t in qs]
    for j,q in enumerate(Q):
        rhs=collections.Counter({i:M[i][j] for i in range(r) if M[i][j]});e=2*j+(1 if odd=='true' else 2)
        for k,c in phi.items():
            for l,v in q.items():rhs[k+l]+=c*v
        assert {k:v for k,v in rhs.items() if v}=={e:1,N-e:1}
    pre=s[:s.index('def free :')];quot=s[s.index('set_option maxHeartbeats 0 in\nprivate def quotientCol0'):s.index('def decode :')]
    suffix=template[template.index('private def cp469Cyc'):];suffix=suffix.replace('Fin 32',f'Fin {d}').replace('Fin 96',f'Fin {r}').replace('sectorEmbedding 64 true',f'sectorEmbedding {m} {odd}').replace('sectorSize 64 true',f'sectorSize {m} {odd}').replace('modulus 64',f'modulus {m}').replace('cyclotomic 260',f'cyclotomic {N}').replace('cyc_260',f'cyc_{N}').replace('q130_b1',ns)
    suffix=re.sub(r'^private def cp469Cyc.*$',lambda _: 'private def cp469Cyc : CP469.Terms := '+terms(phi),suffix,flags=re.M)
    suffix=re.sub(r'^private def cp469Quo.*$',lambda _: f'private def cp469Quo : Fin {d} → CP469.Terms := !['+','.join(terms(q) for q in Q)+']',suffix,flags=re.M)
    suffix=re.sub(r'quotientCol0(?:,quotientCol\d+)+',','.join('quotientCol'+str(i) for i in range(d)),suffix)
    if mode=='Merge':
        old='CP469.zeroCoeffs (CP469.normalize\n      (cp469Lhs j ++ CP469.negTerms (cp469Col j) ++\n       CP469.negTerms (CP469.mulTerms cp469Cyc (cp469Quo j))))=true'
        assert suffix.count(old)==1;suffix=suffix.replace(old,'CP472.check (cp469Lhs j) (cp469Col j) cp469Cyc (cp469Quo j)=true').replace('CP469.certificate','CP472.certificate')
    for n in ('cp469_cyc','cp469_quo','cp469_checked'):suffix=suffix.replace('theorem '+n+' ', 'set_option profiler true in\ntheorem '+n+' ',1) if 'theorem '+n+' ' in suffix else suffix.replace('theorem '+n+' :','set_option profiler true in\ntheorem '+n+' :',1)
    src=pre.replace('import PathUAM.PathEvenFiniteCyclotomic\n','import PathUAM.PathEvenFiniteCyclotomic\nimport CP470Core\n'+('import CP472Merge\n' if mode=='Merge' else ''),1)+quot+suffix
    head=lambda s:re.search(r'^theorem column_certificate\s*:(.*?)\s*:= by',s,re.M|re.S).group(1)
    assert head(src)==head(s) and 'theorem row_certificate' not in src and 'theorem basis_certificate' not in src
    dest=('CP472MergeSector' if mode=='Merge' else 'CP472Insert')+'.lean';(out/dest).write_text(src);names=re.findall(r'^#print axioms (.*)$',src,re.M);assert len(names)==6
    manifest[mode]={'sector':ns,'source_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'candidate_sha256':hashlib.sha256(src.encode()).hexdigest(),'targets':names,'columns':d}
(out/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n');print(json.dumps(manifest))
