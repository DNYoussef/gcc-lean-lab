from collections import Counter

from lookup import HERE, collect, need, read

def verify(rows):
    groups = collect(rows)
    counts = Counter()
    for group in groups.values():
        a,b = ({(r["chart"],r["steps"]) for r in group if r["model"]==m} for m in ("literal","reduced"))
        counts["same" if a==b else "partial" if a&b else "different"] += 1
    need(counts == {"same":185,"partial":1,"different":70},"winner sets")
    need(Counter(r["model"] for r in rows)=={"literal":261,"reduced":268},"settings")
    need([(r["steps"],r["bill32"]) for r in groups["B109"]]==[("5","225"),("5","111")],"B109")
    need(groups["B006"][0]["bill32"]=="507" and groups["B116"][0]["steps"]=="141","boundaries")
    tie=[r for r in groups["B156"] if r["model"]=="reduced"]
    need(len(tie)==3 and len({(r["work"],r["size"]) for r in tie})==2,"alias")
    return counts

rows=read(HERE/"Choices.csv")
for wrong in (rows[1:], rows+[rows[0]], [dict(rows[0],size="999")]+rows[1:],
              [dict(rows[0],chart="100")]+rows[1:], [r for r in rows if not (r["id"]=="B156" and r["chart"]=="32")]):
    try:
        verify(wrong)
    except ValueError:
        continue
    raise ValueError("accepted damaged table")
print("LOOKUP_OK",verify(rows),"5 negative controls")

from lookup import candidates,select

groups=candidates()
def tags(group,cap=None):
    return {(r["chart"],r["steps"]) for r in select(group,cap)}

for key,g in groups.items():
    names={(r["chart"],r["steps"]) for r in rows if (r["id"],r["model"])==key}
    need(tags(g)==names,key)
    for r in g:
        larger=any(t["work"]==r["work"] and int(t["size"])<int(r["size"]) for t in g)
        need(r["frontier"]==str(int(not larger)),key)
    need(tags(g,10**10)==tags(g,max(int(r["size"]) for r in g)),key)
need(tags(groups["B006","literal"],14)=={("34","4")},"cap14")
need(tags(groups["B006","literal"])=={("35","9")},"price32")
need(not tags(groups["B006","reduced"],2),"too small")
need(tags(groups["B062","literal"],17)=={("20","1"),("54","1")},"larger tie")
need(tags(groups["B062","literal"],16)=={("54","1")},"smaller cap")
need(tags(groups["B156","reduced"],5)=={("31","8"),("32","8")},"same-size aliases")
print("CAP_TESTS_OK B006, B062, B156, all groups")
