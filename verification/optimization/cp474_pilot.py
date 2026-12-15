"""Generate a dependency-safe core and four isolated Pilot certificate proofs."""
import ast, collections, hashlib, json, re, sys, zipfile
from pathlib import Path
source,artifact,out=map(Path,sys.argv[1:4]);out.mkdir(parents=True,exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(source.read_bytes())=='e7aecb3e7fca8b8ff61105c8205e8cd4ada5269345cda930293bb56c2f9c31ab'
assert sha(artifact.read_bytes())=='cfe38c16d62c44b9051e52e45c7af4c767a693bdfef0bc448cc1246e04cb4ead'
with zipfile.ZipFile(artifact) as z:
    core=z.read('CP470Core.lean').decode(); template=z.read('CP470Sector.lean').decode()
    coretargets=json.loads(z.read('targets.json'))['Core']; assert len(coretargets)==9
assert core.count('import PathUAM.PathEvenFiniteCyclotomic')==1
newcore=core.replace('import PathUAM.PathEvenFiniteCyclotomic','import PathUAM.PathEvenFiniteKernel',1)
(out/'CP474Core.lean').write_text(newcore)
with zipfile.ZipFile(source) as z:
    sources={Path(n).stem:z.read(n).decode() for n in z.namelist() if re.fullmatch(r'cp433-clean-source/PathUAM/\w+\.lean',n)}
s=sources['PathEvenFinitePilot'];assert s.startswith('import PathUAM.PathEvenFiniteKernel\n')
deps=lambda n:set(re.findall(r'^import PathUAM\.(\w+)\s*$',sources[n],re.M))
closure={'PathEvenFiniteKernel'}; frontier=set(closure)
while frontier:
    new=set().union(*(deps(n) for n in frontier))-closure;closure|=new;frontier=new
assert 'PathEvenFinitePilot' not in closure and 'PathEvenFiniteCyclotomic' not in closure

def poly(s):
    s=re.sub(r'[()\s]','',s).replace('+-','-');s=s if s[0] in '+-' else '+'+s
    parts=re.findall(r'([+-])([^+-]+)',s);assert ''.join(a+b for a,b in parts)==s
    p=collections.Counter()
    for sign,t in parts:
        if re.fullmatch(r'\d+',t):i,c=0,int(t)
        else:
            m=re.fullmatch(r'(?:(\d+)\*)?X(?:\^(\d+))?',t);assert m,t
            c,i=int(m[1] or 1),int(m[2] or 1)
        p[i]+=c if sign=='+' else -c
    return {k:v for k,v in p.items() if v}
def terms(p):return '['+','.join(f'({k},{v})' for k,v in sorted(p.items()))+']'
head=lambda s:re.search(r'^theorem column_certificate\s*:(.*?)\s*:= by',s,re.M|re.S)[1]
manifest={}; snippets=[]; reports=[]
for ns,body in re.findall(r'^namespace (q\d+_b[01])\s*\n(.*?)^end \1\s*$',s,re.M|re.S):
    m,odd=re.search(r'^theorem column_certificate\s*:\s*∀ j : Fin \(sectorSize (\d+) (true|false)\),',body,re.M).groups();m=int(m);N=4*(m+1)
    M=ast.literal_eval(re.search(r'^def M\s*:[^\n]+? := (!\[.*?)(?=^\S|\Z)',body,re.M|re.S)[1].replace('!','').strip());r,d=len(M),len(M[0]);assert all(len(row)==d for row in M)
    phi=poly(re.search(r'^theorem cyc_'+str(N)+r' : cyclotomic '+str(N)+r' ℚ = (.*?) := by',s,re.M)[1]);Q=[poly(x) for x in re.search(r'^def Q : Fin \d+ → ℚ\[X\] := !\[(.*)\]$',body,re.M)[1].split(',')];assert len(Q)==d
    for j,q in enumerate(Q):
        rhs=collections.Counter({i:M[i][j] for i in range(r) if M[i][j]});e=2*j+(1 if odd=='true' else 2)
        for k,c in phi.items():
            for l,v in q.items():rhs[k+l]+=c*v
        assert {k:v for k,v in rhs.items() if v}=={e:1,N-e:1},(ns,j)
    b=template[template.index('private def cp469Cyc'):template.index('end q130_b1')].replace('Fin 32',f'Fin {d}').replace('Fin 96',f'Fin {r}').replace('sectorEmbedding 64 true',f'sectorEmbedding {m} {odd}').replace('sectorSize 64 true',f'sectorSize {m} {odd}').replace('modulus 64',f'modulus {m}').replace('cyclotomic 260',f'cyclotomic {N}').replace('cyc_260',f'cyc_{N}')
    b=re.sub(r'^private def cp469Cyc.*$',lambda _: 'private def cp469Cyc : CP469.Terms := '+terms(phi),b,flags=re.M)
    b=re.sub(r'^private def cp469Quo.*$',lambda _: f'private def cp469Quo : Fin {d} → CP469.Terms := !['+','.join(terms(q) for q in Q)+']',b,flags=re.M)
    b=re.sub(r',quotientCol0(?:,quotientCol\d+)+','',b)
    assert head(b)==head(body) and 'quotientCol' not in b
    (out/(ns+'.snippet.txt')).write_text(b)
    snippets.append('namespace '+ns+'\nopen PathUAM.EvenFinitePrune.Pilot.'+ns+'\n'+b+'end '+ns+'\n')
    names=['CP474Pilot.'+ns+'.'+n for n in ['cp469_cyc','cp469_quo','cp469_col','cp469_lhs','cp469_checked','column_certificate']];reports+=names
    manifest[ns]={'columns':d,'targets':names,'snippet_sha256':sha(b.encode())}
assert len(manifest)==4 and sum(x['columns'] for x in manifest.values())==22
# Only use original M/Q/cyclotomic definitions and formulas, not the old column certificate.
text='import CP474Core\nimport PathUAM.PathEvenFinitePilot\nnoncomputable section\nopen Polynomial\nopen scoped BigOperators\nopen PathUAM EvenParity EvenGlobalCover PathUAM.EvenFinitePrune.Pilot\nnamespace CP474Pilot\n'+'\n'.join(snippets)+'end CP474Pilot\n'+''.join('#print axioms '+n+'\n' for n in reports)
(out/'CP474Pilot.lean').write_text(text)
(out/'manifest.json').write_text(json.dumps({'core_targets':coretargets,'pilot_targets':reports,'sectors':manifest,'core_dependency_closure':sorted(closure),'core_sha256':sha(newcore.encode()),'pilot_sha256':sha(text.encode())},indent=2)+'\n')
print('CP474 PREFLIGHT',len(closure),'original ancestors;',len(manifest),'sectors,',sum(x['columns'] for x in manifest.values()),'columns;',len(reports),'targets')
