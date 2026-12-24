"""Exact examples only. No site access or external dependencies."""
from itertools import permutations, product, combinations
from collections import defaultdict, Counter

if not __debug__:
    raise RuntimeError("Use Python without -O")

def images(x):
    return {tuple(a*b for a,b in zip(p,s)) for p in permutations(x)
            for s in product((-1,1), repeat=3)}

def profile(x,y):
    def key(a,b):
        return sorted((abs(u),abs(v),(u*v>0)-(u*v<0)) for u,v in zip(a,b))
    return tuple(min(key(x,y),key(y,x)))

def reading(x,y):
    return sum(u*v*(u*u+v*v) for u,v in zip(x,y))

def distance2(x,y):
    return sum((u-v)**2 for u,v in zip(x,y))

def check_profiles(x):
    # Ground truth by applying one signed permutation to both endpoints.
    partners=images(x)-{x}
    for y in partners:
        matches=set()
        for order in permutations(range(3)):
            for signs in product((-1,1),repeat=3):
                def move(v):
                    return tuple(v[i]*s for i,s in zip(order,signs))
                a,b=move(x),move(y)
                if a==x:matches.add(b)
                if b==x:matches.add(a)
        assert matches=={z for z in partners if profile(x,y)==profile(x,z)}

check_profiles((0,1,1))
check_profiles((1,2,3))
x=(1,2,3)
others=images(x)-{x}
groups=Counter(profile(x,y) for y in others)
values={reading(x,y) for y in others}
assert len(others)==47 and Counter(groups.values())=={1:19,2:14}
assert len(values)==33 and len({distance2(x,y) for y in others})==23
assert min(abs(a-b) for a,b in combinations(values,2))==4
for a,b in product(others,repeat=2):
    assert (profile(x,a)==profile(x,b))==(reading(x,a)==reading(x,b))
a,b=(2,1,3),(1,3,2)
assert distance2(x,a)==distance2(x,b)==2 and profile(x,a)!=profile(x,b)
assert (reading(x,a),reading(x,b))==(182,158)
print("PASS 47 partners, 33 classes, 23 distances, distinct readings",reading(x,a),reading(x,b))
x,a,b=(1,3,8),(8,3,1),(-8,-1,3)
assert reading(x,a)==reading(x,b)==1202 and profile(x,a)!=profile(x,b)
assert (distance2(x,a),distance2(x,b))==(98,122)
rank=lambda r:tuple({1:1,3:2,8:3}[abs(t)]*(1 if t>0 else -1) for t in r)
assert (reading(rank(x),rank(a)),reading(rank(x),rank(b)))==(92,38)
print("PASS raw collision 1202, rank readings",reading(rank(x),rank(a)),reading(rank(x),rank(b)))

def rings(n):
    # Consecutive rings have five vertices. Poles are 5*n and 5*n+1.
    faces=[]
    for i in range(5):
        j=(i+1)%5
        faces.extend([(5*n,i,j),(5*n+1,5*(n-1)+i,5*(n-1)+j)])
        for k in range(n-1):
            a,b=5*k+i,5*k+j
            faces.extend([(a,b,a+5),(b,b+5,a+5)])
    return faces

def refine(faces):
    ids={}
    def mid(a,b):
        return ids.setdefault(tuple(sorted((a,b))),12+len(ids))
    result=[]
    for x,y,z in faces:
        a,b,c=mid(x,y),mid(y,z),mid(z,x)
        result.extend([(x,a,c),(y,b,a),(z,c,b),(a,b,c)])
    return result

def analyze(faces):
    links=defaultdict(lambda:defaultdict(set))
    assert len({tuple(sorted(f)) for f in faces})==len(faces)
    for f in faces:
        assert len(set(f))==3
        for x,y,z in permutations(f):
            links[x][y].add(z)
    deg={x:len(g) for x,g in links.items()}
    assert set(deg.values())<={5,6}
    for g in links.values():
        assert all(len(v)==2 for v in g.values())
        reached={next(iter(g))}
        for _ in g:reached|=set().union(*(g[v] for v in reached))
        assert reached==g.keys()
    edges=sum(deg.values())//2
    assert len(links)-edges+len(faces)==2
    choices=[]
    for x,g in links.items():
        for y,opp in g.items():
            a,b=sorted(opp)
            if x<y and deg[x]==deg[y]==6 and deg[a]==deg[b]==5 and b not in links[a]:
                choices.append((x,y,a,b))
    return edges,choices

fine=refine(rings(2))
assert analyze(fine)==(120,[])
f=rings(3)
edges,choices=analyze(f)
assert edges==45 and len(choices)==5 and (5,6,1,10) in choices
changed=[t for t in f if not {5,6}<=set(t)]+[(1,10,5),(1,10,6)]
assert (1,10,5,6) in analyze(changed)[1]
frequency=3
squared=frequency**2
print("PASS five flips among 45 edges, inverse flip legal, zero among 120 after refinement")
assert (squared%4, squared%9)==(1,0) and 3%squared!=0
print(f"PASS arithmetic note: {squared} mod 4 = {squared%4}, {squared} mod 9 = {squared%9}. Mesh refinement tested at frequency two only.")
