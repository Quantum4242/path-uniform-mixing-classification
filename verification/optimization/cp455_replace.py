"""Prepare replacement candidates only, retaining original module names and public theorem text.
Run on the CP433 frozen source and CP442 dag.json; never write into the frozen tree.
Compilation and independent statement/axiom audit remain separate gates.
"""
import ast, hashlib, json, re, sys
from pathlib import Path

src, dagfile, out = map(Path, sys.argv[1:4])
assert src.resolve() != out.resolve() and src.resolve() not in out.resolve().parents
out.mkdir(parents=True, exist_ok=True)
dag = json.loads(dagfile.read_text())
assert len(dag['nodes']) == 817 and len(dag['roots']) == 36
starts = {ast.literal_eval(k): 16*i for i,k in enumerate(dag['roots'])}
pat = re.compile(r'private theorem (cp294Key\d+)\s*:\s*lookup\s*(!\[[^\]]+\])\s*=\s*iNumerator\s+(\d+)\s+(true|false)\s+8\s+\(liftKey\s+(!\[[^\]]+\])\)\s*:= by')
sha = lambda s: hashlib.sha256(s.encode()).hexdigest()
records=[]
for f in sorted((src/'PathUAM').glob('PathEvenFiniteGapQ*Coeff.lean')):
    s=f.read_text()
    public=re.findall(r'^(?:theorem|def|lemma|abbrev) (\w+)',s,re.M)
    assert public==['checked_coefficients'],(f,public)
    private=re.findall(r'^private (?:theorem|def) (\w+)',s,re.M)
    heads=list(pat.finditer(s))
    assert len(heads)==sum(x.startswith('cp294Key') for x in private)
    first=s.index('private def cp294Hist')
    prefix=s[:first]
    assert prefix.count('\n\nnoncomputable section')==1
    prefix=prefix.replace('\n\nnoncomputable section','\nimport CP454Key\nimport CP453Support\n\nnoncomputable section',1)
    prefix+='set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'
    tail=s[s.rfind('set_option maxRecDepth 100000 in',0,s.index('theorem checked_coefficients')):]
    assert tail.count('theorem checked_coefficients')==1
    names=[]; body=[]
    for m in heads:
        name,k,n,b,k2=m.groups()
        assert k==k2
        h=tuple(map(int,k[2:-1].split(',')))
        assert len(h)==9 and min(h)>=0 and sum(h)==int(n)
        p=tuple(i for i in range(1,9) for _ in range(h[i]))
        start=starts[int(b=='true'),p]
        names.append(name)
        body.append(m.group()+f'\n  symm\n  apply CP454Key.numerator_eq {n} {b} {k} {start} (lookup {k}) CP453Support.all_supported\n  · decide +kernel\n  · decide +kernel\n  · decide +kernel\n\n')
    assert re.findall(r'· exact (cp294Key\d+)',tail)==names,(f,'public proof mapping')
    text=prefix+''.join(body)+tail
    assert [m.group() for m in pat.finditer(text)]==[m.group() for m in heads]
    assert text.endswith(tail)
    (out/f.name).write_text(text)
    records.append(dict(file=f.name,original_sha256=sha(s),candidate_sha256=sha(text),public_tail_sha256=sha(tail),keys=len(names),original_lines=len(s.splitlines()),candidate_lines=len(text.splitlines()),removed_private=[x for x in private if x not in names]))
assert len(records)==26 and sum(r['keys'] for r in records)==367
assert sum(r['original_lines'] for r in records)==282895
report={'status':'candidate only; original production unchanged; not Lean certified','modules':26,'keys':367,'original_lines':sum(r['original_lines'] for r in records),'candidate_lines':sum(r['candidate_lines'] for r in records),'records':records}
(out/'replacement-manifest.json').write_text(json.dumps(report,indent=2))
print({k:v for k,v in report.items() if k!='records'})
