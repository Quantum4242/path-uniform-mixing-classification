import json,re,hashlib
from pathlib import Path
from collections import Counter
import sys
w=Path(sys.argv[1]); report=Path(sys.argv[2])
files=sorted((w/'PathUAM').glob('PathEvenFiniteGapQ*Coeff.lean'))
assert len(files)==26
stats=[]
for p in files:
    s=p.read_text();ls=s.splitlines()
    kinds=Counter()
    for l in ls:
        t=l.strip()
        if not t:kinds['blank']+=1
        elif t.startswith(('--','/-','-/')):kinds['comment_delimiter_or_line']+=1
        elif re.match(r'(?:if\s+.*then|!\[|[⟨(\[]\s*-?\d)',t):kinds['literal_or_lookup_row']+=1
        elif re.match(r'(?:theorem|private theorem|lemma|def|private def|#print axioms|set_option|import|namespace|end)\b',t):kinds['declaration_or_directive']+=1
        else:kinds['other']+=1
    stats.append({'file':p.name,'lines':len(ls),'kinds':dict(kinds),'first_nonempty_lines':[x[:240] for x in ls if x.strip()][:20],'last_nonempty_lines':[x[:240] for x in ls if x.strip()][-18:]})
old=json.loads(report.read_text())
assert old['modules']==1209 and old['lean_lines_including_root']==447730
totals=Counter()
for d in stats:totals.update(d['kinds'])
assert sum(totals.values())==282895
print('CP435 COEFF PROFILE',json.dumps({'totals':dict(totals),'largest':sorted(stats,key=lambda s:-s['lines'])[:2],'template_groups':len(old['lexically_matching_template_groups']),'modules_in_template_groups':sum(map(len,old['lexically_matching_template_groups']))},ensure_ascii=False))
Path(sys.argv[3]).write_text(json.dumps({'coefficient_modules':stats,'totals':dict(totals),'template_groups':old['lexically_matching_template_groups'],'note':'Lexical classifications only; not proof equivalence.'},indent=2))
