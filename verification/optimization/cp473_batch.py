"""Generate remaining 19 nonpilot sector candidates from the frozen successful template.
Pilot sectors need separate dependency-minimal core integration. Never change original project."""
import ast,collections,hashlib,json,re,sys,zipfile
from pathlib import Path
source,artifact,expansion,out=map(Path,sys.argv[1:5]);out.mkdir(parents=True,exist_ok=True)
assert hashlib.sha256(source.read_bytes()).hexdigest()=='e7aecb3e7fca8b8ff61105c8205e8cd4ada5269345cda930293bb56c2f9c31ab'
assert hashlib.sha256(artifact.read_bytes()).hexdigest()=='cfe38c16d62c44b9051e52e45c7af4c767a693bdfef0bc448cc1246e04cb4ead'
assert hashlib.sha256(expansion.read_bytes()).hexdigest()=='c5ea55603460af490979830ec2cfd9ba6eefb7c3ce39ad756ad3d5ab0587eb7e'
def restore(z,mode,stem,digest,names):
    v=json.loads(z.read('results.json'))[mode];assert v['accepted'] and v['exit']==0 and v['audited']==len(names)
    a=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",z.read(mode+'.log').decode())
    assert len(a)==len(names) and {n for n,_ in a}==set(names) and all({x.strip() for x in ax.split(',') if x.strip()}<={'propext','Classical.choice','Quot.sound'} for _,ax in a)
    b=z.read(stem+'.olean');assert hashlib.sha256(b).hexdigest()==v['olean_sha256']==digest
    (out/(stem+'.olean')).write_bytes(b)
with zipfile.ZipFile(artifact) as z:
    restore(z,'Core','CP470Core','1a567cb78611c7b22ec69e55215f4aa87b092c701ba3c488d9de3c6720883c00',json.loads(z.read('targets.json'))['Core'])
    template=z.read('CP470Sector.lean').decode()
with zipfile.ZipFile(expansion) as z:
    restore(z,'MergeLib','CP472Merge','c4e1c535fd2d37bcefd45e8c4ff7f4a9fd850fa992cb7a1d17400aa90769ace7',['CP472.'+n for n in ['value_mergeFuel','value_merge','value_nonzero','value_mul','certificate']])
def poly(s):
    s=re.sub(r'[()\s]','',s).replace('+-','-');s=s if s[0] in '+-' else '+'+s
    pieces=re.findall(r'([+-])([^+-]+)',s);assert ''.join(a+b for a,b in pieces)==s,s
    p=collections.Counter()
    for sign,t in pieces:
        if re.fullmatch(r'\d+',t):i,c=0,int(t)
        else:
            m=re.fullmatch(r'(?:(\d+)\*)?X(?:\^(\d+))?',t);assert m,t
            c,i=int(m[1] or 1),int(m[2] or 1)
        p[i]+=c if sign=='+' else -c
    return {k:v for k,v in p.items() if v}
def terms(p):return '['+','.join(f'({k},{v})' for k,v in sorted(p.items()))+']'
head=lambda s:re.search(r'^theorem column_certificate\s*:(.*?)\s*:= by',s,re.M|re.S).group(1)
base='cp433-clean-source/PathUAM/'
manifest={}
with zipfile.ZipFile(source) as z:
    cycs={}
    for file in ['PathEvenFinitePilot.lean','PathEvenFiniteCyclotomic.lean']:
        for N,expr in re.findall(r'^theorem cyc_(\d+) : cyclotomic \d+ ℚ = (.*?) := by',z.read(base+file).decode(),re.M):cycs[int(N)]=poly(expr)
    for file in sorted(z.namelist()):
        if not re.fullmatch(base+r'PathEvenFiniteCases\d+(?:Q\d+B[01])?\.lean',file):continue
        s=z.read(file).decode()
        for ns,body in re.findall(r'^namespace (q\d+_b[01])\s*\n(.*?)^end \1\s*$',s,re.M|re.S):
            if ns in {'q130_b1','q112_b1','q140_b1'}:continue
            m,odd=re.search(r'^theorem column_certificate\s*:\s*∀ j : Fin \(sectorSize (\d+) (true|false)\),',body,re.M).groups();m=int(m);N=4*(m+1)
            M=ast.literal_eval(re.search(r'^def M\s*:[^\n]+? := (!\[.*?)(?=^\S|\Z)',body,re.M|re.S)[1].replace('!','').strip());r,d=len(M),len(M[0]);assert all(len(row)==d for row in M)
            phi=cycs[N];qs=re.findall(r'^private def quotientCol(\d+) : ℚ\[X\] := (.*)$',body,re.M)
            qdef=re.search(r'^def Q : Fin \d+ → ℚ\[X\] := !\[(.*)\]$',body,re.M)[1]
            assert [int(i) for i,_ in qs]==list(range(d)) and qdef==','.join('quotientCol'+str(i) for i in range(d))
            Q=[poly(t) for _,t in qs]
            for j,q in enumerate(Q):
                rhs=collections.Counter({i:M[i][j] for i in range(r) if M[i][j]});e=2*j+(1 if odd=='true' else 2)
                for k,c in phi.items():
                    for l,v in q.items():rhs[k+l]+=c*v
                assert {k:v for k,v in rhs.items() if v}=={e:1,N-e:1},(ns,j)
            suffix=template[template.index('private def cp469Cyc'):].replace('Fin 32',f'Fin {d}').replace('Fin 96',f'Fin {r}').replace('sectorEmbedding 64 true',f'sectorEmbedding {m} {odd}').replace('sectorSize 64 true',f'sectorSize {m} {odd}').replace('modulus 64',f'modulus {m}').replace('cyclotomic 260',f'cyclotomic {N}').replace('cyc_260',f'cyc_{N}').replace('q130_b1',ns)
            suffix=re.sub(r'^private def cp469Cyc.*$',lambda _: 'private def cp469Cyc : CP469.Terms := '+terms(phi),suffix,flags=re.M)
            suffix=re.sub(r'^private def cp469Quo.*$',lambda _: f'private def cp469Quo : Fin {d} → CP469.Terms := !['+','.join(terms(q) for q in Q)+']',suffix,flags=re.M)
            suffix=re.sub(r',quotientCol0(?:,quotientCol\d+)+',lambda _: ''.join(',quotientCol'+str(i) for i in range(d)),suffix)
            pre=s[:s.index('namespace q')].replace('import PathUAM.PathEvenFiniteCyclotomic\n','import PathUAM.PathEvenFiniteCyclotomic\nimport CP470Core\n',1)+'namespace '+ns+'\n\n'+body[:body.index('def free :')]
            quot=body[body.index('set_option maxHeartbeats 0 in\nprivate def quotientCol0'):body.index('def decode :')]
            for n in ('cp469_cyc','cp469_quo','cp469_checked'):suffix=suffix.replace('theorem '+n,'set_option profiler true in\ntheorem '+n,1)
            product_terms=sum(len(phi)*len(q) for q in Q)
            if product_terms>1000:
                old='CP469.zeroCoeffs (CP469.normalize\n      (cp469Lhs j ++ CP469.negTerms (cp469Col j) ++\n       CP469.negTerms (CP469.mulTerms cp469Cyc (cp469Quo j))))=true'
                assert suffix.count(old)==1
                suffix=suffix.replace(old,'CP472.check (cp469Lhs j) (cp469Col j) cp469Cyc (cp469Quo j)=true').replace('CP469.certificate','CP472.certificate')
                pre=pre.replace('import CP470Core\n','import CP470Core\nimport CP472Merge\n')
            if ns=='q130_b0':
                old=re.search(r'^  fin_cases j <;> norm_num \[cp469Quo,CP469.value,Q,.*$',suffix,re.M);assert old
                new='  fin_cases j\n'+'\n'.join('  · norm_num [cp469Quo,CP469.value,Q,quotientCol'+str(i)+',Matrix.cons_val_zero,Matrix.cons_val_succ] <;> ring' for i in range(d))
                suffix=suffix[:old.start()]+new+suffix[old.end():]
            src=pre+quot+suffix;assert head(src)==head(body) and 'theorem row_certificate' not in src and 'theorem basis_certificate' not in src
            names=re.findall(r'^#print axioms (.*)$',src,re.M);assert len(names)==6
            stem='CP473_'+ns;(out/(stem+'.lean')).write_text(src)
            manifest[ns]={'module':stem,'original_module':Path(file).stem,'original_sha256':hashlib.sha256(s.encode()).hexdigest(),'candidate_sha256':hashlib.sha256(src.encode()).hexdigest(),'columns':d,'product_terms':product_terms,'quotient_terms':sum(map(len,Q)),'mode':'merge' if product_terms>1000 else 'insert','selective_quotient':ns=='q130_b0','targets':names}
assert len(manifest)==19 and sum(v['columns'] for v in manifest.values())==389
shards=[[],[],[],[]];loads=[0]*4
for ns,v in sorted(manifest.items(),key=lambda kv:-(kv[1]['product_terms']+100*kv[1]['columns'])):
    i=min(range(4),key=lambda i:loads[i]);shards[i].append(ns);loads[i]+=v['product_terms']+100*v['columns']
(out/'shards.json').write_text(json.dumps(shards,indent=2)+'\n')
(out/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n');print('prepared',len(manifest),'sectors',sum(v['columns'] for v in manifest.values()),'columns',shards,loads)
