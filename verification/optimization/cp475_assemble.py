"""CP475: assemble certified column proof bodies; no formal build claim.
All inputs are pinned artifact ZIPs. Check every accepted target and byte digest.
Preserve all prior declarations outside the 26 column proof regions.
"""
import collections,hashlib,json,re,sys,zipfile
from pathlib import Path
D,out=map(Path,sys.argv[1:3]);out.mkdir(parents=True,exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
pins=json.loads((Path(__file__).parent/'cp475_pins.json').read_text())
zs={}
for n,(_,h) in pins['artifacts'].items():
    p=D/(n+'.zip');assert sha(p.read_bytes())==h,n;zs[n]=zipfile.ZipFile(p)
orig=zs['cp433-source'];opt=zs['cp460-optimized-source'];pref=opt.namelist()[0].split('/.github/')[0]+'/'
original={Path(n).stem:orig.read(n).decode() for n in orig.namelist() if re.fullmatch(r'cp433-clean-source/PathUAM/\w+\.lean',n)}
files={n[len(pref):]:opt.read(n) for n in opt.namelist() if n.startswith(pref) and len(n)>len(pref) and not n.endswith('/')}
base={Path(n).stem:v.decode() for n,v in files.items() if re.fullmatch(r'PathUAM/\w+\.lean',n)}
assert len(base)==1235 and len(original)==1209
for line in files['SHA256SUMS'].decode().splitlines():
    h,n=line.split(None,1);n=n.removeprefix('*').removeprefix('./');assert sha(files[n])==h,n
allowed={'propext','Classical.choice','Quot.sound'}
def verify(z,mode,stem,targets):
    v=json.loads(z.read('results.json'))[mode];assert v['accepted'] and v['exit']==0 and v['audited']==len(targets)
    log=z.read(mode+'.log').decode()
    rows=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
    assert len(rows)==len(targets) and {n for n,_ in rows}==set(targets)
    assert all({a.strip() for a in ax.split(',') if a.strip()}<=allowed for _,ax in rows) and 'sorryAx' not in log and 'declaration uses' not in log
    b=z.read(stem+'.olean');assert len(b)==v['olean_bytes'] and sha(b)==v['olean_sha256'];return z.read(stem+'.lean').decode(),v
head=lambda s:re.search(r'^theorem column_certificate\s*:(.*?)\s*:= by',s,re.M|re.S)[1]
def block(s,ns):
    m=re.search(r'^namespace '+ns+r'\s*\n(.*?)^end '+ns+r'\s*$',s,re.M|re.S);assert m,ns;return m[1]
sectors={};evidence={}
def register(ns,b,source,v,targets):
    assert ns not in sectors
    b='private def cp469Cyc'+b.split('private def cp469Cyc',1)[1]
    sectors[ns]=b;evidence[ns]={'evidence':source,'metrics':v,'targets':targets,'snippet_sha256':sha(b.encode())}
z=zs['cp471-reflection-success'];ct=json.loads(z.read('targets.json'))
oldcore,_=verify(z,'Core','CP470Core',ct['Core']);s,v=verify(z,'Sector','CP470Sector',ct['Sector']);register('q130_b1',block(s,'q130_b1'),'CP471',v,ct['Sector'])
z=zs['cp472-expansion-success'];em=json.loads(z.read('manifest.json'))
for ns,mode,stem in [('q112_b1','Insert','CP472Insert'),('q140_b1','Merge','CP472MergeSector')]:
    t=em[mode]['targets'];s,v=verify(z,mode,stem,t);register(ns,block(s,ns),'CP472',v,t)
mergetargets=['CP472.'+n for n in ['value_mergeFuel','value_merge','value_nonzero','value_mul','certificate']]
merge,_=verify(z,'MergeLib','CP472Merge',mergetargets)
for i in range(4):
    z=zs[f'cp473-shard{i}'];m=json.loads(z.read('manifest.json'));rs=json.loads(z.read('results.json'))
    assert set(rs)==set(z.read('assigned.txt').decode().split())
    for ns in rs:
        a=m[ns];s,v=verify(z,ns,a['module'],a['targets']);assert sha(s.encode())==a['candidate_sha256'] and sha(original[a['original_module']].encode())==a['original_sha256']
        register(ns,block(s,ns),f'CP473-shard{i}',v,a['targets'])
z=zs['cp474-pilot-success'];m=json.loads(z.read('manifest.json'));core,vc=verify(z,'CP474Core','CP474Core',m['core_targets']);pilot,vp=verify(z,'CP474Pilot','CP474Pilot',m['pilot_targets'])
assert sha(core.encode())==m['core_sha256'] and sha(pilot.encode())==m['pilot_sha256']
assert core.replace('import PathUAM.PathEvenFiniteKernel','import PathUAM.PathEvenFiniteCyclotomic',1)==oldcore
for ns,a in m['sectors'].items():
    b=z.read(ns+'.snippet.txt').decode();assert sha(b.encode())==a['snippet_sha256'] and b.strip() in pilot
    register(ns,b,'CP474',vp,a['targets'])
assert len(sectors)==26
new=dict(base);new['CP474Core']=core;new['CP472Merge']=merge.replace('import CP470Core','import PathUAM.CP474Core',1)
assert new['CP472Merge']!=merge
extra=collections.defaultdict(list);extra['CP474Core']=m['core_targets'];extra['CP472Merge']=mergetargets
changed={};seen=set();region=re.compile(r'(?:^set_option [^\n]+ in\n)*^theorem column_certificate\s*:.*?(?=^theorem frequency_kernel\b)',re.M|re.S)
for module,s in base.items():
    if not re.fullmatch(r'PathEvenFinite(?:Pilot|Cases\d+(?:Q\d+B[01])?)',module):continue
    assert s==original[module],module
    uses_merge=False
    def repl(mt):
        global uses_merge
        ns,b=mt.group(2),mt.group(3);assert ns not in seen and ns in sectors;seen.add(ns)
        snippet=sectors[ns].replace('set_option profiler true in\n','').rstrip()+'\n\n'
        assert head(snippet)==head(b),ns
        old=list(region.finditer(b));assert len(old)==1 and len(re.findall(r'^(?:theorem|def|private def|lemma) ',old[0][0],re.M))==1
        uses_merge=uses_merge or 'CP472.certificate' in snippet
        namespace='PathUAM.EvenFinitePrune.'+('Pilot' if module=='PathEvenFinitePilot' else 'Concrete')+'.'+ns
        extra[module]+=[namespace+'.'+n for n in ['cp469_cyc','cp469_quo','cp469_col','cp469_lhs','cp469_checked']]
        updated=b[:old[0].start()]+snippet+b[old[0].end():];assert updated.replace(snippet,old[0][0],1)==b
        return mt.group(1)+updated+mt.group(4)
    t=re.sub(r'(^namespace (q\d+_b[01])\s*\n)(.*?)(^end \2\s*$)',repl,s,flags=re.M|re.S)
    assert t!=s
    first=s.splitlines()[0];assert first.startswith('import PathUAM.')
    t=t.replace(first+'\n',first+'\nimport PathUAM.CP474Core\n'+('import PathUAM.CP472Merge\n' if uses_merge else ''),1)
    t=t.rstrip()+'\n'+''.join('#print axioms '+n+'\n' for n in extra[module])
    new[module]=t;changed[module]={'old_sha256':sha(s.encode()),'new_sha256':sha(t.encode()),'new_targets':len(extra[module]),'uses_merge':uses_merge}
assert seen==set(sectors) and len(changed)==16 and sum(len(v) for v in extra.values())==144
assert {n:v['new_sha256'] for n,v in changed.items()}==pins['locally_verified_changed_hashes']
oldtargets=files['audit-targets.txt'].decode();rows=[l.split() for l in oldtargets.splitlines() if l.strip()];assert len(rows)==10173
added=[(n,t) for n in sorted(extra) for t in extra[n]]
assert len({t for _,t in rows+added})==10317
files['audit-targets.txt']=(oldtargets.rstrip()+'\n'+''.join(n+' '+t+'\n' for n,t in added)).encode()
root=files['PathUAM.lean'].decode();oldroot=re.findall(r'^#print axioms (\S+)\s*$',root,re.M);assert len(oldroot)==10200
root='import PathUAM.CP474Core\nimport PathUAM.CP472Merge\n'+root.rstrip()+'\n'+''.join('#print axioms '+t+'\n' for _,t in added)
files['PathUAM.lean']=root.encode();assert len(re.findall(r'^#print axioms (\S+)\s*$',root,re.M))==10344
for n,s in new.items():files['PathUAM/'+n+'.lean']=s.encode()
deps={n:set(re.findall(r'^import PathUAM\.(\w+)\s*$',s,re.M)) for n,s in new.items()}
assert len(new)==1237 and all(v<=new.keys() for v in deps.values())
known=set();waves=[]
while len(known)<len(deps):
    ready=sorted(n for n,v in deps.items() if n not in known and v<=known);assert ready,'cycle';waves.append(ready);known.update(ready)
affected=set(changed)|{'CP474Core','CP472Merge'}
while True:
    more={n for n,d in deps.items() if d&affected}-affected
    if not more:break
    affected|=more
old_changed={n for n in original if original[n]!=base[n]};old_shared=set(base)-set(original)
assert len(old_changed)==len(old_shared)==26 and len(affected)==822 and len(affected&(old_changed|old_shared))==26
inv=json.loads(files['verification/original-inventory.json'])
assert sha(files['verification/original-inventory.json'])=='bd28f431c4c074df90829dd1bb14fe39ea07aba181cb27ceac96b50b98a06ba0'
assert len(inv['module_targets'])==8552 and set(inv['module_targets'])<={t for _,t in rows+added}
assert set(re.findall(r'^import PathUAM\.(\w+)\s*$',root,re.M))==set(new)
summary={'status':'assembled source only; formal compilation pending','sectors':sorted(seen),'columns':504,'modules':1237,'module_targets':10317,'root_targets':10344,'original_inventory_sha256':sha(files['verification/original-inventory.json']),'changed_existing_modules':changed,'new_modules':['CP474Core','CP472Merge'],'new_targets':added,'affected_modules':sorted(affected),'unaffected_modules':sorted(set(new)-affected),'affected_old_integrated':sorted((old_shared|old_changed)&affected),'topological_waves':[len(v) for v in waves],'formal_core_dependency':sorted(deps['CP474Core']),'formal_merge_dependency':sorted(deps['CP472Merge']),'lean_lines_including_root':sum(len(s.splitlines()) for s in new.values())+len(root.splitlines()),'evidence':evidence}
assert summary['lean_lines_including_root']==174530
files['verification/cp475-assembly.json']=(json.dumps(summary,indent=2)+'\n').encode();files.pop('SHA256SUMS')
files['SHA256SUMS']=''.join(sha(b)+'  '+n+'\n' for n,b in sorted(files.items())).encode()
for n,b in files.items():
    p=out/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
print('CP475 ASSEMBLY',len(seen),len(new),10317,10344,len(affected),summary['lean_lines_including_root'])
