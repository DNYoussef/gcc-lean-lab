"""Read the retrospective price-32 or size-limited results. Python 3.10+, standard library."""
import argparse
import csv
from pathlib import Path

HERE = Path(__file__).resolve().parent
AXIS = "-2 -1 -1/2 log 1/2 1 3/2 2 3 4".split()
MODELS = ("literal", "reduced")
FIELDS = "id k m n a b y0 prior_time prior_state model chart time state steps work size bill32".split()


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def read(path):
    with path.open(encoding="ascii", newline="") as stream:
        return list(csv.DictReader(stream))


def collect(rows):
    groups = {}
    for r in rows:
        key = r["id"]
        i, steps, work, size, bill = (int(r[k]) for k in ("chart","steps","work","size","bill32"))
        need(0 <= i < 100 and steps > 0 and work > 0 and size >= 0, key)
        need((AXIS[i//10], AXIS[i%10]) == (r["time"], r["state"]), key+" chart")
        need(work + 32*size == bill and r["model"] in MODELS, key+" bill")
        group = groups.setdefault(key, [])
        need(not group or all(group[0][k] == r[k] for k in FIELDS[:9]), key+" inputs")
        for old in group:
            if old["model"] == r["model"]:
                need(old["bill32"] == r["bill32"] and old["chart"] != r["chart"], key+" tie")
        group.append(r)
    need(set(groups) == {f"B{i:03}" for i in range(1,257)}, "ID coverage")
    for key, group in groups.items():
        need({r["model"] for r in group} == set(MODELS), key+" missing bill")
    return groups


def candidates():
    groups = {}
    for r in read(HERE/"Settings.csv"):
        key = (r["id"],r["model"])
        i = int(r["chart"])
        need(0 <= i < 100 and int(r["steps"])>0 and int(r["work"])>0 and int(r["size"])>=0,key)
        need((AXIS[i//10],AXIS[i%10])==(r["time"],r["state"]),key)
        group = groups.setdefault(key,[])
        for other in group:
            dw = int(r["work"])-int(other["work"])
            ds = int(r["size"])-int(other["size"])
            need(other["chart"] != r["chart"] and (dw*ds < 0 or dw==0),key)
        group.append(r)
    need(set(groups)=={(f"B{i:03}",m) for i in range(1,257) for m in MODELS},"missing front")
    return groups


def select(group,cap=None):
    allowed = [r for r in group if cap is None or int(r["size"])<=cap]
    if not allowed:
        return []
    def score(r):
        return int(r["work"]) + (32*int(r["size"]) if cap is None else 0)
    best = min(map(score,allowed))
    return [r for r in allowed if score(r)==best]


def show(rows,cap):
    p = rows[0]
    print("{id}   y' = ({k}) x^({m}) y^({n})   x from {a} to {b}, initial y = {y0}".format(**p))
    print("Before scoring: time {prior_time}, state {prior_state}. No step prediction.".format(**p))
    print("After scoring: one part per million in both implementations. All positive step counts.")
    print("1 means ordinary. Other numbers are powers. Log means natural logarithm.")
    groups = candidates()
    if cap is not None:
        print(f"Size limit {cap}. Minimize work only. Larger equal-work ties are marked.")
    for m in MODELS:
        chosen = select(groups[p["id"],m],cap)
        if not chosen:
            print(m+": no qualifying setting fits.")
        for r in chosen:
            desc = "{model}: time {time}, state {state}, steps {steps} | work {work}, size {size}".format(**r)
            if cap is None:
                desc += " | bill at 32 = "+str(int(r["work"])+32*int(r["size"]))
            elif r["frontier"]=="0":
                desc += " | larger equal-work tie, off the frontier"
            print(desc)
    if cap is None:
        print("All price-32 ties shown. No size cap or ranking by raw error.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("id", help="B001 through B256")
    parser.add_argument("--cap",type=int,help="maximum size instead of a price")
    args = parser.parse_args()
    if args.cap is not None and args.cap < 0:
        parser.error("Size limit must be nonnegative")
    key = args.id.upper()
    by_id = collect(read(HERE/"Choices.csv"))
    if key not in by_id:
        parser.error("Use B001 through B256")
    show(by_id[key],args.cap)
