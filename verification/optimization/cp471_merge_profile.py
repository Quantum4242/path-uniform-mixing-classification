"""Exact independent replay of every original column certificate. No Lean claim."""
import ast,collections,hashlib,json,re,sys,zipfile
from pathlib import Path
source,out=map(Path,sys.argv[1:3]); digest=hashlib.sha256(source.read_bytes()).hexdigest();assert digest=='e7aecb3e7fca8b8ff61105c8205e8cd4ada5269345cda930293bb56c2f9c31ab'
def poly(s):
    # Original generator's restricted additive signed integer monomial grammar.
    s=re.sub(r'[()\s]','',s)
    s=s.replace('+-','-')
    if s[0] not in '+-':s='+'+s
    pieces=re.findall(r'([+-])([^+-]+)',s);assert ''.join(a+b for a,b in pieces)==s,s
    p=collections.Counter()
    for sign,term in pieces:
        if re.fullmatch(r'\d+',term):i,c=0,int(term)
        else:
            m=re.fullmatch(r'(?:(\d+)\*)?X(?:\^(\d+))?',term);assert m,term
            c,i=int(m[1] or 1),int(m[2] or 1)
        p[i]+=c if sign=='+' else -c
    return {k:v for k,v in p.items() if v}
def conv(a,b):
    p=collections.Counter()
    for i,x in a.items():
        for j,y in b.items():p[i+j]+=x*y
    return {k:v for k,v in p.items() if v}
def terms(p): return sorted(p.items())
def insert_count(ts):
    out=[]; cmp=0; visits=0
    for k,c in reversed(ts):
        if c==0:continue
        i=0
        while i<len(out):
            visits+=1;cmp+=1
            if k==out[i][0]:
                out[i]=(k,c+out[i][1]);break
            cmp+=1
            if k<out[i][0]:
                out.insert(i,(k,c));break
            i+=1
        else:out.append((k,c))
    assert not any(c for _,c in out)
    return visits,cmp

def merge(a,b):
    out=[];i=j=visits=cmps=0
    while i<len(a) and j<len(b):
        visits+=1;cmps+=1
        k,c=a[i];l,d=b[j]
        if k==l:out.append((k,c+d));i+=1;j+=1
        else:
            cmps+=1
            if k<l:out.append(a[i]);i+=1
            else:out.append(b[j]);j+=1
    out.extend(a[i:]);out.extend(b[j:]);return out,visits,cmps

def merged_count(lhs,col,phi,q):
    out=[];visits=cmps=0
    for k,c in reversed(terms(phi)):
        out,v,w=merge([(k+l,-c*d) for l,d in terms(q)],out);visits+=v;cmps+=w
    out,v,w=merge([(k,-c) for k,c in terms(col)],out);visits+=v;cmps+=w
    out,v,w=merge(terms(lhs),out);visits+=v;cmps+=w
    assert not any(c for _,c in out)
    return visits,cmps

with zipfile.ZipFile(source) as z:
    base='cp433-clean-source/PathUAM/'
    cycs={}
    for fn in ('PathEvenFinitePilot.lean','PathEvenFiniteCyclotomic.lean'):
        for n,expr in re.findall(r'^theorem cyc_(\d+) : cyclotomic \d+ ℚ = (.*?) := by',z.read(base+fn).decode(),re.M):
            cycs[int(n)]=poly(expr)
    # Check the imported cyclotomic formulas independently against exact cyclotomic polynomials.
    from sympy import Poly,cyclotomic_poly,Symbol
    x=Symbol('x'); used=set();records=[]
    for fn in z.namelist():
        if not re.fullmatch(base+r'PathEvenFinite(?:Pilot|Cases\d+(?:Q\d+B[01])?)\.lean',fn):continue
        for name,b in re.findall(r'^namespace (q\d+_b[01])\s*\n(.*?)^end \1\s*$',z.read(fn).decode(),re.M|re.S):
            a=re.search(r'^def M\s*:[^\n]+? := (!\[.*?)(?=^\S|\Z)',b,re.M|re.S);assert a,name
            M=ast.literal_eval(a[1].replace('!','').strip()); r,d=len(M),len(M[0]);assert all(len(row)==d for row in M)
            h=re.search(r'^theorem column_certificate\s*:\s*∀ j : Fin \(sectorSize (\d+) (true|false)\),',b,re.M);assert h,name
            m=int(h[1]);odd=h[2]=='true';N=4*(m+1);assert d==(m+1)//2 if odd else d==m//2
            phi=cycs[N];used.add(N);assert phi=={k[0]:int(v) for k,v in Poly(cyclotomic_poly(N,x),x).terms()}
            qs=re.findall(r'^private def quotientCol(\d+) : ℚ\[X\] := (.*)$',b,re.M)
            qvec=re.search(r'^def Q : Fin \d+ → ℚ\[X\] := !\[(.*)\]$',b,re.M)[1]
            if qs:
                assert [int(i) for i,_ in qs]==list(range(d)) and qvec==','.join('quotientCol'+str(i) for i in range(d));Q=[poly(s) for _,s in qs]
            else: Q=[poly(s) for s in qvec.split(',')]
            assert len(Q)==d
            rows=[]
            for j,q in enumerate(Q):
                e=2*j+(1 if odd else 2);assert e<N-e
                col={i:M[i][j] for i in range(r) if M[i][j]};prod=conv(phi,q);rhs=collections.Counter(col);rhs.update(prod)
                rhs={k:v for k,v in rhs.items() if v};assert rhs=={e:1,N-e:1},(name,j,rhs)
                # Dense coefficient-vector bound: every exponent of every product lies within this exact range.
                bound=max(e,N-e,r-1,max(phi)+max(q,default=0));assert all(i<=bound for i in prod)
                old_v,old_c=insert_count(terms({e:1,N-e:1})+[(i,-M[i][j]) for i in range(r)]+[(k+l,-c*d) for k,c in terms(phi) for l,d in terms(q)])
                new_v,new_c=merged_count({e:1,N-e:1},col,phi,q)
                rows.append({'old_visits':old_v,'old_comparisons':old_c,'new_visits':new_v,'new_comparisons':new_c,'j':j,'lhs_exponents':[e,N-e],'column_terms':len(col),'quotient_terms':len(q),'product_terms':len(phi)*len(q),'normalized_product_terms':len(prod),'coefficient_bound':bound})
            records.append({'sector':name,'module':Path(fn).stem,'matrix_rows':r,'columns':d,'cyclotomic':N,'cyclotomic_terms':len(phi),'dense_column_entries':r*d,'nonzero_column_entries':sum(x['column_terms'] for x in rows),'quotient_terms':sum(x['quotient_terms'] for x in rows),'product_terms':sum(x['product_terms'] for x in rows),'normalized_product_terms':sum(x['normalized_product_terms'] for x in rows),'coefficient_slots':sum(x['coefficient_bound']+1 for x in rows),'records':rows,**{k:sum(t[k] for t in rows) for k in ['old_visits','old_comparisons','new_visits','new_comparisons']}})
assert len(records)==26 and len({x['sector'] for x in records})==26
keys=['columns','dense_column_entries','nonzero_column_entries','quotient_terms','product_terms','normalized_product_terms','coefficient_slots','old_visits','old_comparisons','new_visits','new_comparisons'];total={k:sum(v[k] for v in records) for k in keys}
report={'status':'exact independent integer coefficient replay of original statements; not Lean proof or performance benchmark','source_sha256':digest,'sectors':26,'cyclotomic_formulas':sorted(used),'totals':total,'records':records}
out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(total));print('q130_b1',json.dumps({k:v for k,v in next(x for x in records if x['sector']=='q130_b1').items() if k!='records'}))
