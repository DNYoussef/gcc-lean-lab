"""Read only previously recorded proposals, measurements and winning sets."""
from pathlib import Path
from fractions import Fraction as F
import csv,io,sys

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'Unseen cost'))
from prices import source,prepare,price,axes,modes,need
from check import controls,trials,expected,certify,first,unseen

def emit(name,rows):
    s=io.StringIO()
    w=csv.DictWriter(s,rows[0].keys(),lineterminator='\n')
    w.writeheader()
    w.writerows(rows)
    raw=s.getvalue().encode('ascii')
    file=here/name
    if '--write' in sys.argv:file.write_bytes(raw)
    need(file.read_bytes()==raw,name)

def details():
    tables,pred=prepare()
    controls()
    data=trials(tables)
    winners=expected(tables)
    with (source/'Forecasts.csv').open(encoding='ascii',newline='') as f:
        records=list(csv.DictReader(f))
    forecasts={(r['id'],r['bill']):r for r in records}
    need(len(forecasts)==len(records)==384,'forecast count')
    out=[]
    for name,lines in tables.items():
        d=pred[name]
        arms=data[name]
        candidates={c['chart']:c for c in d['candidates']}
        leader=d['candidates'][0]['chart']
        identity=d['candidates'][-1]['chart']
        need(identity%10==5 and 55 not in candidates,'role definitions')
        charts=[*candidates,55]
        firsts={i:first(arms[i]) for i in charts}
        need(all(n and unseen(arms[i])>n for i,n in firsts.items()),'hindsight gap')
        ref={}
        for m in modes:
            best,ties,_=certify(lines,arms,m)
            need(ties==winners[name,m],'tie dropped')
            ref[m]=best
            p=d[m]
            pick=p['chart'],p['steps']
            short=min(price(lines[i][m],firsts[i]) for i in candidates)
            cols='chart steps price passed hit minimum ties ordinary_steps ordinary_price shortlist_minimum'.split()
            check=[*pick,p[m],int(arms[pick[0]][pick[1]]),int(pick in ties),best,len(ties),
                   firsts[55],price(lines[55][m],firsts[55]),short]
            need([int(forecasts[name,m][col]) for col in cols]==check,'forecast disagreement')
        for i in charts:
            h=firsts[i]
            n=candidates[i]['steps'] if i in candidates else None
            passed=arms[i][n] if n else None
            role='ordinary' if i==55 else 'both' if leader==identity else 'first' if i==leader else 'second'
            row=dict(id=name,chart=i,time=axes[i//10],state=axes[i%10],role=role,
                     proposed_steps=n,passed=int(passed) if n else None,first_pass_steps=h,
                     step_difference=n-h if n else None)
            for m in modes:
                base,rate,size=lines[i][m]
                best=ref[m]
                row[m+'_selected']=int(d[m]['chart']==i)
                row[m+'_minimum']=best
                row[m+'_size']=size
                for stage,count,ok in [('proposed',n,passed),('first',h,True)]:
                    prefix=m+'_'+stage+'_'
                    charge=price(lines[i][m],count) if count else None
                    row[prefix+'work']=base+rate*count if count else None
                    row[prefix+'bill']=charge
                    row[prefix+'hit']=int((i,count) in winners[name,m]) if count else None
                    row[prefix+'extra']=charge-best if ok else None
                    row[prefix+'regret']=str(F(charge-best,best)) if ok else None
                    if ok:need(charge>=best and (charge==best)==bool(row[prefix+'hit']),'hit test')
            out.append(row)
    need(len(out)==len({(r['id'],r['chart']) for r in out})==544,'distinct count')
    return out

def summary(rows):
    for m in modes:
        groups=dict(first=[r for r in rows if r['role'] in ('first','both')],
                    second=[r for r in rows if r['role'] in ('second','both')],
                    ordinary=[r for r in rows if r['role']=='ordinary'],
                    selected=[r for r in rows if r[m+'_selected']])
        # This summary compares bills only. Both rows stay in Candidates.csv
        # when the two retuned candidates have equal cost.
        groups['shortlist']=[min((a,b),key=lambda r:r[m+'_first_bill'])
                             for a,b in zip(groups['first'],groups['second'])]
        for role,group in groups.items():
            need(len(group)==len({r['id'] for r in group})==192,'denominator')
            for when in ('proposed','first'):
                if when=='proposed' and role in ('ordinary','shortlist'):continue
                field=m+'_'+when+'_regret'
                regrets=[F(r[field]) for r in group if r[field] is not None]
                yield dict(bill=m,role=role,steps=when,cases=len(group),passing=len(regrets),
                           hits=regrets.count(0),costly=len(regrets)-regrets.count(0),
                           misses=len(group)-len(regrets),mean_regret_among_passes=str(sum(regrets)/len(regrets)),
                           max_regret_among_passes=str(max(regrets)))

if __name__=='__main__':
    rows=details()
    # Tied roles must not be counted twice in the candidate file.
    need(sum(r['role']=='both' for r in rows)==32,'duplicate role count')
    emit('Candidates.csv',rows)
    emit('Summary.csv',list(summary(rows)))
    print('ALL_PROPOSALS_OK 544 distinct rows, 32 merged roles, 384 forecasts and all price ties')
