"""Descriptive paired read of frozen public B and U outcomes only."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter,defaultdict
import csv,sys,json,io
HERE=Path(__file__).resolve().parent
SRC=HERE.parents[1]/"New equations"
U=SRC/"Unseen coefficients"
sys.path.insert(0,str(SRC/"Step sensitivity/Kernels"))
import audit
AXES="-2 -1 -1/2 log 1/2 1 3/2 2 3 4".split()
BILLS=["literal","reduced"]
def need(x,msg):
    if not x:raise ValueError(msg)
def read(path):
    with path.open(encoding="ascii",newline="") as f:return list(csv.DictReader(f))

def inputs():
    cases=read(SRC/"Beyond cancellation/cases.csv")+read(U/"Inputs.csv")
    picks={};short=defaultdict(set);wins=defaultdict(set)
    for a in read(HERE.parent/"Steps by hand/Scores.csv"):
        short[a["id"]].add(int(a["chart"]))
        for bill in BILLS:
            if a[bill+"_chosen"]=="1":
                picks[a["id"],bill]=(int(a["chart"]),int(a["steps"]),int(a["joint"]),int(a[bill+"_hit"]))
    for a in read(HERE.parent/"All steps lookup/Choices.csv"):
        wins[a["id"],a["model"]].add((int(a["chart"]),int(a["steps"]),int(a["bill32"])))
    for key,f in json.loads((U/"Predictions.json").read_text("ascii")).items():
        short[key].update(p["chart"] for p in f["candidates"])
    for a in read(U/"Winners.csv"):
        wins[a["id"],a["bill"]].add((int(a["chart"]),int(a["steps"]),int(a["price"])))
    for a in read(U/"Forecasts.csv"):
        index=a["id"],a["bill"]
        picks[index]=tuple(int(a[k]) for k in ["chart","steps","passed","hit"])
        need(len(wins[index])==int(a["ties"]),"tie omission")
        need(any(i in short[index[0]] for i,n,c in wins[index])==(a["minimum"]==a["shortlist_minimum"]),"oracle")
    return cases,picks,short,wins

def analysis():
    cases,picks,short,wins=inputs()
    out=[];pairs=defaultdict(list)
    for a in cases:
        key=a["id"];k,m,n=[F(a[t]) for t in ("k","m","n")]
        p=str(m+1) if m!=-1 else "log"
        pairs[key[0],k,m,n,a["y0"]].append(key)
        need({AXES[i//10] for i in short[key]}=={p},"clock")
        for bill in BILLS:
            i,count,passed,hit=picks[key,bill]
            winner=wins[key,bill]
            charts={c for c,_,_ in winner}
            need(i in short[key] and bool(hit)==any(i==c and count==s for c,s,_ in winner),"identity")
            need(hit<=passed and len({v for _,_,v in winner})==1,"inconsistent minimum")
            same={c for c in charts if AXES[c//10]==p}
            prices=set()
            for c,s,v in winner:
                pair=AXES[c//10],AXES[c%10]
                w,z=audit.costs(k,m,n,(*pair,s))["literal" if bill=="literal" else "autonomous_package"]
                need(w+32*z==v,"price")
                prices.add((w,z))
            clocks={AXES[c//10] for c in charts}
            alt=clocks-{"1","log"}
            loss="hit" if hit else "count" if i in charts else "choice" if short[key]&charts else "state" if same else "clock"
            out.append(dict(id=key,bill=bill,k=a["k"],m=a["m"],n=a["n"],y0=a["y0"],direction="forward" if a["a"]=="1" else "reverse",p=p,
                passed=passed,hit=hit,chosen_chart=int(i in charts),shortlist=int(bool(short[key]&charts)),clock=int(bool(same)),loss=loss,
                tied=int(len(winner)>1),different_pairs=int(len(prices)>1),time_only="prescribed" if same else "identity" if clocks=={"1"} else "log" if clocks=={"log"} else "power" if alt==clocks else "mixed",
                ordinary_state=int(any(c%10==5 for c in charts)),winners=" ".join(f"{c}/{s}" for c,s,v in sorted(winner))))
    need(len(out)==896,"coverage")
    for cohort in ("B","U"):
        g={k:v for k,v in pairs.items() if k[0]==cohort}
        need(all(len(v)==2 for v in g.values()),"pairs")
        laws={t[:4] for t in g}
        print(cohort,len(laws),"laws",len(g),"mirror pairs")
        print("across bills", Counter("same" if a==b else "overlap" if a&b else "disjoint" for key in [i for v in g.values() for i in v] for a,b in [tuple({(i,n) for i,n,c in wins[key,m]} for m in BILLS)]))
        for bill in BILLS:
            rows={a["id"]:a for a in out if a["id"][0]==cohort and a["bill"]==bill}
            need(all({rows[i]["direction"] for i in pair}=={"forward","reverse"} for pair in g.values()),"directions")
            print(bill,{k:sum(a[k] for a in rows.values()) for k in ["passed","hit","chosen_chart","shortlist","clock","tied","different_pairs"]})
            print(Counter(a["loss"] for a in rows.values()),Counter(a["time_only"] for a in rows.values()))
            print("paired hits",Counter(sum(rows[i]["hit"] for i in v) for v in g.values()),"perfect laws",sum(all(rows[i]["hit"] for t,v in g.items() if t[:4]==law for i in v) for law in laws))
            print("forward/reverse",*[sum(a["hit"] for a in rows.values() if a["direction"]==d) for d in ["forward","reverse"]])
            print("mirror disjoint",sum({i for i,n,c in wins[a,bill]}.isdisjoint(i for i,n,c in wins[b,bill]) for a,b in g.values()))
            if cohort=="U":
                print("clock all alternative sets",Counter(tuple(sorted({AXES[c//10] for c,s,v in wins[k,bill]})) for k in rows if rows[k]["tied"]))
                print("subset clock losses", Counter((a["time_only"],a["ordinary_state"]) for a in rows.values() if a["loss"]=="clock"))
                print("clock miss with ordinary state",sum(a["ordinary_state"] for a in rows.values() if a["loss"]=="clock"))
                print("hits by p",Counter(a["p"] for a in rows.values() if a["hit"]))
    return out

need(len({(21,3),(32,6)})==2 and 137+32*17==233+32*14==681 and 137+32*17!=233+32*15,"U016 tie control")
rows=analysis()
b=io.StringIO();writer=csv.DictWriter(b,fieldnames=list(rows[0]),lineterminator="\n")
writer.writeheader();writer.writerows(rows)
target=HERE/"Comparison.csv"
if sys.argv[1:]==["--create"]:
    with target.open("x",encoding="ascii",newline="") as f:f.write(b.getvalue())
need(target.read_text("ascii")==b.getvalue(),"output changed")
print("SHIFT_OK",len(rows))
