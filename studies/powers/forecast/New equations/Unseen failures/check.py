"""Read archived endpoints only. Python 3.10+, standard library."""
import csv, io, json, sys
from decimal import Decimal as D, getcontext
from fractions import Fraction
from pathlib import Path

here = Path(__file__).resolve().parent
src = here.parent / 'Unseen coefficients'
getcontext().prec = 85
P = json.loads((src/'Predictions.json').read_text('ascii'))
def read(name):
    with (src/(name+'.csv')).open(encoding='ascii') as f:
        yield from csv.DictReader(f)

def need(ok, why):
    if not ok:
        raise ValueError(why)

def num(s):
    f = Fraction(s)
    return D(f.numerator)/f.denominator

I = {v['id']:v for v in read('Inputs')}
F = {(v['id'],v['bill']):v for v in read('Forecasts')}
W = {(v['id'],v['bill']):v for v in read('Winners')}
bad = [key for key,v in F.items() if v['passed']=='0']
ids = sorted(set(i for i,bill in bad))
need(len(I)==192 and len(F)==384 and len(bad)==12 and len(ids)==7,'scope')
T = {}
for v in read('Trials'):
    if v['id'] in ids:
        key = v['id'],int(v['chart']),int(v['steps'])
        need(key not in T,'duplicate')
        T[key] = v

bills = ('literal','reduced')
rows = [['id','direction','chart','p','q','N','lead_ppm','local4_ppm','decode4_ppm',
         'sum4_ppm','two_terms_ppm','literal_ppm','reduced_ppm','residual_literal_ppm',
         'first_N','first_literal_ppm','first_reduced_ppm','other_chart','other_N',
         'other_literal_ppm','other_reduced_ppm','other_pass','other_first_N',
         'reverse_id','reverse_same_chart_N','reverse_same_chart_pass']]
fees = [['id','bill','predicted','first_same','extra','other_predicted','other_pass',
         'best_shortlist','winner_chart','winner_N','minimum','same_gap','shortlist_gap']]
def fmt(v):
    return f'{v:.9f}'

for i in ids:
    k,m,n,a,b,y = [num(I[i][s]) for s in 'k m n a b y0'.split()]
    p,r = m+1,1-n
    z = k*(b**p-a**p)/p/y**r
    A = 1+r*z
    ref = y*A**(1/r)
    def test(c,h):
        t = T[i,c,h]
        e = [(D.from_float(float.fromhex(t[s]))/ref-1)*10**6 for s in bills]
        ok = max(map(abs,e))<=1
        need(int(t['passed'])==ok,'flag mismatch')
        return ok,*map(fmt,e)
    def first(c):
        return next(h for h in range(1,10001) if test(c,h)[0])
    choices = {P[i][s]['chart'] for j,s in bad if i==j}
    need(len(choices)==1,'different failed predictions')
    c, = choices
    u, = [v for v in P[i]['candidates'] if v['chart']==c]
    v, = [v for v in P[i]['candidates'] if v['chart']!=c]
    q,N = num(u['state']),u['steps']
    d,H = v['chart'],v['steps']
    j,l = first(c),first(d)
    ok,x1,x2 = test(c,N)
    alt,y1,y2 = test(d,H)
    need(not ok and j==N+1 and u['degree']=='2' and num(u['time'])==p,'count')
    t = q-r
    C = t*(5*r-4*q)/24
    E = r*t*(q+r)/48-q*(t*t-r*t)/8+q*q*t/2-q**3/4+r**3/4
    lead = 10**6*C*z**3/A**2/N**2
    need(abs(lead-D(u['lead'])*10**6/N**2)<D('1e-10'),'leading term')
    fac = 10**6*z**4*(1+A)/(2*A**3*N**3)
    local,shift = E*fac,r*C*fac
    total = lead+local+2*shift
    rev, = [j for j in I if I[j]['a']==I[i]['b'] and I[j]['b']==I[i]['a']
            and all(I[i][s]==I[j][s] for s in ('k','m','n','y0'))]
    peer, = [w for w in P[rev]['candidates'] if w['chart']==c]
    rev_trial, = [t for t in read('Trials') if t['id']==rev and int(t['chart'])==c
                  and int(t['steps'])==peer['steps']]
    rows.append([i,'forward' if b>a else 'backward',c,u['time'],u['state'],N,
                 *map(fmt,(lead,local,shift,shift,total)),x1,x2,fmt(D(x1)-total),
                 j,*test(c,j)[1:],d,H,y1,y2,int(alt),l,rev,peer['steps'],rev_trial['passed']])
    for bill in bills:
        if (i,bill) not in bad:
            continue
        f,w = F[i,bill],W[i,bill]
        rate = 44 if bill=='literal' else 9
        for cand in (u,v):
            changed = num(cand['state'])!=1
            base = 5+32*(8+9*changed) if bill=='literal' else 4+2*changed+32*(3+2*changed)
            need(cand[bill]==base+rate*cand['steps'],'cost')
        same = u[bill]+rate*(j-N)
        short = min(same,v[bill]+rate*(l-H))
        best = int(w['price'])
        need(int(f['price'])==u[bill] and int(f['shortlist_minimum'])==short
             and int(f['minimum'])==best and int(f['ties'])==1,'price')
        fees.append([i,bill,u[bill],same,rate,v[bill],int(alt),short,w['chart'],
                     w['steps'],best,same-best,short-best])
for name,data in [('Errors',rows),('Prices',fees)]:
    buf = io.StringIO()
    csv.writer(buf,lineterminator='\n').writerows(data)
    path = here/(name+'.csv')
    if sys.argv[1:]==['--write']:
        path.write_bytes(buf.getvalue().encode('ascii'))
    need(buf.getvalue()==path.read_text('ascii'),'table mismatch')
print('PASS 7 distinct settings, 12 bills, complete first-pass prefixes and prices')
