"""Audit all written menu endpoints. Run python -B audit.py [--write]."""
import csv
import io
import math
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
GRID = HERE.parent / "Beyond cancellation"
MODELS = ("axes", "body", "package", "literal", "literal_package",
          "reduced_package", "reduced_body", "autonomous_body", "autonomous_package", "reduced_added")
LIMIT = F(1, 10**6)


def read(name):
    with (GRID / name).open(encoding="ascii", newline="") as stream:
        yield from csv.DictReader(stream)


@lru_cache(maxsize=None)
def expression(k, m, n, t, s):
    p = None if t == "log" else F(t)
    q = None if s == "log" else F(s)
    coefficient = k * (q or 1) / (p or 1)
    powers = []
    logs = []
    for name, chart, rate in (("v", p, m+1), ("u", q, n-1)):
        if chart is None:
            if rate:
                logs.append((name, rate))
        else:
            exponent = rate/chart + (1 if name == "u" else -1)
            if exponent:
                powers.append((name, exponent))
    factors = len(powers) + bool(logs) + (coefficient != 1)
    body = max(0, factors-1) + sum(e != 1 for _, e in powers)
    if logs:
        body += len(logs) + sum(a != 1 for _, a in logs)
    # Experiment B's node weights on this canonical expression only.
    weighted = sum(1 + (0 if e == 1 else 1 if e.denominator == 1 else 2)
                   for _, e in powers)
    if logs:
        weighted += 2 + len(logs) + int(len(logs) > 1)
    weighted += int(len(powers) + bool(logs) > 1)
    return body, weighted, coefficient, powers, logs


def costs(k, m, n, key):
    t, s, steps = key
    body, weighted, _, powers, logs = expression(k,m,n,t,s)
    changed_t, changed_s = int(t!="1"), int(s!="1")
    changes = changed_t + changed_s
    package = body + changed_t + 2*changed_s
    # Each reduced call uses its simplified slope. Two time endpoints and
    # the initial state are mapped, and the requested endpoint decoded once.
    reduced = 2 + 2*changes + steps*(10 + 2*body)
    autonomous = reduced if any(v=="v" for v,e in powers+logs) else reduced - 5*steps
    literal = 5 + steps*(44 - 6*(t=="log") - 7*(s=="log"))
    wrapper = (0 if t=="1" else 5 if t=="log" else 8)
    wrapper += (0 if s=="1" else 5 if s=="log" else 9)
    added = max(0, weighted - expression(k,m,n,"1","1")[1])
    return dict(zip(MODELS, ((2*steps, changes),(2*steps,body),
        (2*steps,package),(literal,wrapper),(literal,package),
        (reduced,package),(reduced,body),(autonomous,body),(autonomous,package),(reduced,added))))


def strict(rows, model):
    points = {j: scores[model] for j, scores in rows.items()}
    return {j for j,point in points.items()
            if sum(all(a<=b for a,b in zip(other,point)) for other in points.values())==1}


def keytext(key):
    return "|".join(map(str,key))


def write_output(text, filename):
    path = HERE / filename
    if sys.argv[1:] == ["--write"]:
        path.write_bytes(text.encode("ascii"))
    if path.read_bytes() != text.encode("ascii"):
        raise ValueError("stale " + filename)


def run():
    if sys.argv[1:] not in ([], ["--write"]):
        raise ValueError("use --write to regenerate")
    counts = Counter()
    tasks = {r["id"]:tuple(map(F, (r["k"],r["m"],r["n"]))) for r in read("cases.csv")}
    refs = {r["id"]:F(r["value"]) for r in read("Reference/reference.csv")}
    adequate = defaultdict(dict)
    seen = defaultdict(set)
    for r in read("Menu/menu.csv"):
        name=r["id"]
        key=r["time"],r["state"],int(r["steps"])
        if key in seen[name]:
            raise ValueError("duplicate grid row")
        seen[name].add(key)
        if r["valid"] == "0":
            counts["invalid"]+=1
            continue
        if int(r["calls"]) != 2*key[2]:
            raise ValueError("wrong call count")
        err=abs(F(float(r["estimate"]))/refs[name]-1)
        if err <= LIMIT:
            adequate[name][key]=err
    if set(tasks)!=set(refs) or set(tasks)!=set(seen) or set(map(len,seen.values()))!={400}:
        raise ValueError("incomplete grid")
    pairs={r["id"]:r for r in read("Expression cost/Pairs.csv")}
    counts["adequate_rows"]=sum(map(len,adequate.values()))
    counts["adequate_cases"]=len(adequate)
    for raw in (False,True):
        report(tasks,adequate,pairs,raw)
    print("tasks",len(tasks),"rows",sum(map(len,seen.values())),"invalid",counts["invalid"],
          "adequate",counts["adequate_rows"],"cases",counts["adequate_cases"])
    print("GRID_COST_AUDIT_OK")


def report(tasks,adequate,pairs,raw):
    counts=Counter()
    out=io.StringIO()
    w=csv.writer(out,lineterminator="\n")
    columns = (*MODELS, "literal_and_body", "literal_and_package",
               "literal_and_reduced_package","literal_and_reduced_body","literal_and_reduced_added","axes_literal_packages","literal_and_autonomous_package","shared_packages","literal_and_autonomous_body","all_unfloored","all_including_added")
    w.writerow(["id","adequate","prior_pair",*columns])
    for name,params in tasks.items():
        rows={key:costs(*params,key) for key in adequate[name]}
        ranked = ({j:{m:(*p,adequate[name][j]) for m,p in row.items()}
                   for j,row in rows.items()} if raw else rows)
        sets={model:strict(ranked,model) for model in MODELS}
        if not raw and name in pairs:
            row=pairs[name]
            if {keytext(key) for key in sets["axes"]}!={row["A_key"],row["B_key"]}:
                raise ValueError("source pair mismatch")
            for key in sets["axes"]:
                prefix="A" if keytext(key)==row["A_key"] else "B"
                if (rows[key]["body"][1],rows[key]["package"][1]) != (
                    int(row[prefix+"_body"]),int(row[prefix+"_package"])):
                    raise ValueError("source formula size mismatch")
        sets["literal_and_body"]=sets["literal"] & sets["body"]
        sets["literal_and_package"]=sets["literal"] & sets["package"]
        sets["literal_and_reduced_package"]=sets["literal"] & sets["reduced_package"]
        sets["literal_and_reduced_body"]=sets["literal"] & sets["reduced_body"]
        sets["literal_and_reduced_added"]=sets["literal"] & sets["reduced_added"]
        sets["axes_literal_packages"]=set.intersection(*(sets[m] for m in
                                             ("axes","literal","package","reduced_package")))
        sets["literal_and_autonomous_package"]=sets["literal"] & sets["autonomous_package"]
        sets["shared_packages"]=sets["axes_literal_packages"] & sets["autonomous_package"]
        sets["literal_and_autonomous_body"]=sets["literal"] & sets["autonomous_body"]
        sets["all_unfloored"]=set.intersection(*(sets[m] for m in MODELS[:-1]))
        sets["all_including_added"]=sets["all_unfloored"] & sets["reduced_added"]
        encoded=[]
        for model in columns:
            best=sets[model]
            if not raw and len(best)!=len({key[:2] for key in best}):
                raise ValueError("two strict settings share one chart")
            n_charts=len({key[:2] for key in best})
            counts[model,n_charts]+=1
            if name in pairs:
                counts["prior",model,n_charts]+=1
            encoded.append(" ".join(keytext(key) for key in sorted(best)))
        w.writerow([name,len(rows),int(name in pairs),*encoded])
    print("RAW" if raw else "SATURATED")
    write_output(out.getvalue(),"Raw.csv" if raw else "Cases.csv")
    for m in columns:
        print(m,"two or more",sum(v for k,v in counts.items() if isinstance(k,tuple)
              and len(k)==2 and k[0]==m and k[1]>=2),"of prior 48",sum(v for k,v in counts.items()
              if isinstance(k,tuple) and len(k)==3 and k[:2]==("prior",m) and k[2]>=2))


if __name__ == "__main__":
    run()
