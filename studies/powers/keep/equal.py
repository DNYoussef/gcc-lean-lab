"""Post-hoc enumeration on fixed K membership. No solver calls.
Transfer of the historical V cut is outside this K-only replay.
"""
import csv
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path

HERE=Path(__file__).resolve().parent
BLOCK={86,87,88,89,96,97,98,99}
MASKS=list(combinations(sorted(BLOCK),4))
if not __debug__ or len(MASKS)!=70:
    raise RuntimeError("assertions and 70 choices required")

def read(name,digest):
    path=HERE/name
    assert sha256(path.read_bytes()).hexdigest()==digest, name
    with path.open(encoding='ascii',newline='') as stream:
        return list(csv.DictReader(stream))

def losses(keys,drop):
    return {(t,c,n) for t,c,n in keys if c in drop[t]}

def compare(keys,group):
    all_trips=set(group)
    assert all(t in group for t,c,n in keys)
    used={g:{c for t,c,n in keys if group[t]==g} for g in set(group.values())}
    # First count with the union of required charts. Check by direct membership too.
    counts={}
    for g,charts in sorted(used.items()):
        selected={t for t in all_trips if group[t]==g}
        rows={row for row in keys if row[0] in selected}
        choices={cut for cut in MASKS if charts.isdisjoint(cut)}
        assert choices=={cut for cut in MASKS if not losses(rows,dict.fromkeys(selected,cut))}
        counts[g]=len(choices)
    print("required", {str(g):sorted(used[g]) for g in counts}, "choices",counts)
    return counts

def fixed(keys,subjects):
    return {m:losses(keys,dict.fromkeys(subjects,m)) for m in MASKS}

cases=read('Inputs.csv','44184cea4163ad5a28b2204ba6237f09445f2e3ede7563f9af12fab3735c60f1')
panel={r['id']:r for r in cases}
keys=set()
prices=set()
for r in read('Keys.csv','0c8292ed3a14bbbc3947d748a60f645253fe454d60f348c03fd884684a8216e5'):
    key=(r['id'],int(r['chart']),int(r['steps']))
    if key[1] in BLOCK:
        keys.add(key)
        if r['view'].endswith('_price'):
            prices.add(key)
clock={t:min((3,4),key=lambda p:abs(1+F(r['m'])-p)) for t,r in panel.items()}
state={t:F(r['n'])==F(-13,20) for t,r in panel.items()}
direction={t:F(r['a'])<F(r['b']) for t,r in panel.items()}
assert len(keys)==2180 and len(prices)==8
assert compare(keys,dict.fromkeys(panel,0))=={0:0}
assert compare(keys,clock)=={3:5,4:5}
assert compare(keys,direction)=={False:0,True:0}
assert compare(keys,state)=={False:1,True:15}
assert not losses(keys,{t:((86,88,96,98) if g else (87,89,97,99)) for t,g in state.items()})
two_groups=[{c for t,c,n in keys if clock[t]==p} for p in (3,4)]
assert two_groups==[{86,87,88},{96,97,98}]
assert [list(clock.values()).count(g) for g in (3,4)]==[18,18]
good=[(a,b) for a,b in product(MASKS,repeat=2)
      if two_groups[0].isdisjoint(a) and two_groups[1].isdisjoint(b)]
assert len(good)==25
row=((96,97,98,99),(86,87,88,89))
assert row in good and row[::-1] not in good
veto=read('Vetoes.csv','b62429569fd5dcc35d3dcbc67678869bb50f27b7fba41e862a2607a47d8c77de')
planned={r['id']:tuple(map(int,r['dropped'].split())) for r in veto if r['rule']=='5'}
assert planned=={t:row[g-3] for t,g in clock.items()}
assert losses(keys,{t:row[4-g] for t,g in clock.items()})==keys
trips=lambda items:len({t for t,c,n in items})
assert trips(keys)==20
cuts=fixed(keys,panel)
assert min(map(len,cuts.values()))==521 and min(map(trips,cuts.values()))==6
cheap=[cut for cut,bad in cuts.items() if not bad & prices]
assert cheap==[(87,89,97,99)] and len(cuts[cheap[0]])==636
print('K fixed minimum keys',min(map(len,cuts.values())),'price-only choice',cheap)

print('K_ONLY_CUTS_OK 70 fixed, 4900 clock pairs, 25 preserving all six, reverse rejected')
