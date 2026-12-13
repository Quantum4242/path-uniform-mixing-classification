#!/usr/bin/env python3
"""Exercise CP298.5 Python source-generation pipeline on all 26 CP230 sectors.
No Lean compilation; no mathematical certification claim.
"""
from pathlib import Path
import runpy,subprocess,sys,re,tempfile,json,hashlib
from collections import Counter
here=Path(__file__).resolve().parent
archive=here.parent
old=runpy.run_path(str(archive/'checkpoint-230'/'generate230.py'))
generator=archive/'checkpoint-298.5'/'dag2985general.py'
splitter=archive/'checkpoint-298.5'/'split2985general.py'
audit_pat=r'^#print axioms (\S+)[ \t]*$'
for p in (generator,splitter,Path(__file__)):
    compile(p.read_bytes(),str(p),'exec')
report=[]
with tempfile.TemporaryDirectory() as tmp:
    for c in old['cases']:
        q,b,n=c['q'],c['b'],c['n']; sec=f'q{q}_b{b}'
        stem=f'PathEvenFiniteGapQ{q}B{b}'
        w=Path(tmp)/sec; d=w/'PathUAM';d.mkdir(parents=True)
        body,targets=old['sector'](c)
        head='import PathUAM.PathEvenFiniteLookup\n'
        head+=('import PathUAM.PathEvenFinitePilot\n' if q in (20,28) else 'import PathUAM.PathEvenFiniteCases1\n')
        head+='\nnoncomputable section\nopen scoped BigOperators\nnamespace PathUAM.EvenFiniteInteger.Certificates\nopen EvenSectorFourier EvenGlobalCover EvenParity\n\n'
        src=head+body+'end PathUAM.EvenFiniteInteger.Certificates\n'+''.join('#print axioms '+t+'\n' for t in targets)
        p=d/(stem+'.lean'); p.write_text(src)
        root=w/'PathUAM.lean'; root.write_text('import PathUAM.'+stem+'\n'+''.join('#print axioms '+t+'\n' for t in targets))
        audit=w/'audit-targets.txt';audit.write_text(''.join(stem+' '+t+'\n' for t in targets))
        before=Counter(targets)
        subprocess.run([sys.executable,str(splitter),str(w),str(q),str(b)],check=True)
        assert len(list(d.glob('*.lean')))==5
        assert Counter(t for l in audit.read_text().splitlines() for t in [l.split()[1]])==before
        assert Counter(re.findall(audit_pat,root.read_text(),re.M))==before
        coeff=d/(stem+'Coeff.lean');base=d/(stem+'Base.lean')
        original=coeff.read_text(); original_base=base.read_text()
        args=[sys.executable,str(generator),str(w),str(q),str(b)]
        subprocess.run(args,check=True)
        generated=coeff.read_text()
        assert base.read_text()==original_base
        assert re.findall(audit_pat,generated,re.M)==re.findall(audit_pat,original,re.M)
        assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',generated,re.M)
        names=re.findall(r'^private theorem (cp294Read\d+)\b',generated,re.M)
        assert len(names)==len(set(names))
        assert ('congrArg₂ (fun a b : ℤ => a+b)' in generated)==bool(b)
        # Deterministic output from same pristine input.
        coeff.write_text(original);subprocess.run(args,check=True,stdout=subprocess.DEVNULL)
        assert coeff.read_text()==generated
        # Wrong value must be rejected before writing generated source.
        broken=re.sub(r'(if k = !\[[^\]\n]+\] then )(-?\d+)',lambda m:m[1]+str(int(m[2])+1),original_base,count=1)
        assert broken!=original_base
        base.write_text(broken);coeff.write_text(original)
        r=subprocess.run(args,capture_output=True)
        assert r.returncode!=0 and coeff.read_text()==original
        report.append(dict(q=q,b=b,n=n,states=len(names),pruned=generated.count('  apply cp296_read_outside'),bytes=len(generated.encode()),sha256=hashlib.sha256(generated.encode()).hexdigest(),mutation_rejected=True))
assert len(report)==26
print(json.dumps(report,indent=2))
print('PASS 26/26 source-generation fixtures, deterministic outputs, corrupt coefficients rejected; no Lean certification')
if len(sys.argv)>1: Path(sys.argv[1]).write_text(json.dumps(report,indent=2)+'\n')
