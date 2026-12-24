"""Who can pay a charge collected on peace? Arithmetic is exact.
Run python -S -B assessment.py from this directory.
"""
from itertools import combinations, product
from fractions import Fraction as Q
from response import g, require, dot

# The whole adverse trajectory is known. The charge is collected only
# if no offer was taken. Every outside responder is absent on date four.
BUDGET = (0, 1, 0, 10)
MIGRATE, PEACE = g.peace()
S = tuple(g.GROUPS)
ROW = {s: tuple(int(i in g.members(s)) for i in range(3)) for s in S}


def offers(t, m, s):
    coalition = g.total(s, g.strength(t, m, 2))
    outside = 0 if t == 3 else g.total(7-s, g.strength(t, m, 2))
    p = Q(coalition, coalition + outside + g.BASE[t] + 4*BUDGET[t])
    value = g.total(s, PEACE[t, m])
    loss = g.LOSS*len(g.members(s))
    pure = p*g.PRIZE[t] - (1-p)*loss
    both = p*(g.PRIZE[t]+Q(3*value,4)) + (1-p)*(Q(3*value,4)-loss)
    return max(pure, both)


def limits(first):
    return {s: min((g.total(s,v)-offers(t,m,s), t, m)
                   for (t,m),v in PEACE.items() if t >= first)
            for s in S}


def dynamic(charges, pay_on_bid=0):
    # Independent recursion. A fixed group can change each person's
    # migration and return choice before considering further bids.
    wins = ties = 0
    improving_plan = False
    for s in S:
        bill = g.total(s, charges)
        value = {}
        for t in reversed(range(4)):
            for m in g.ALL if t == 3 else (0,):
                gross = g.total(s,PEACE[t,m])
                if t < 3:
                    bid = max(g.contest(t,m,s,BUDGET[t],gross,Q(3,4),2))
                else:
                    a = g.total(s, g.strength(t,m,2))
                    base = g.BASE[t]+4*BUDGET[t]
                    bid = Q(3*gross,4) + Q(a*g.PRIZE[t]-base*g.LOSS*len(g.members(s)), a+base)
                bid -= pay_on_bid*bill
                wins += int(bid > gross-bill)
                ties += int(bid == gross-bill)
                if t == 3:
                    stay = max(sum(g.BACK[i] if r & (1<<i) else
                                   g.AWAY[i] if m & (1<<i) else g.HOME[i]
                                   for i in g.members(s))
                               for r in g.ALL if not r & ~(m & s)) - bill
                elif t == 2:
                    stay = g.total(s,g.FLOW[t]) + max(value[3,r | (MIGRATE & ~s)] -
                          g.total(r,g.MOVE) for r in g.ALL if not r & ~s)
                else:
                    stay = g.total(s,g.FLOW[t]) + value[t+1,0]
                value[t,m] = max(stay, bid)
                require(value[t,m] >= gross-bill, 'peaceful choices missing')
                improving_plan |= value[t,m] > gross-bill
    require(improving_plan == (wins > 0),'local test and dynamic improvement disagree')
    return wins, ties


def ceiling(m):
    # Cost of the nine covers. Mutual sign conventions are checked below
    # against direct intersections of the coalition half-spaces.
    return min(m[6],sum(m[i] for i in (0,1,3)),
               m[0]+m[5],m[1]+m[4],m[3]+m[2],
               m[2]+m[4],m[2]+m[5],m[4]+m[5],
               (m[2]+m[4]+m[5])*Q(1,2))


def cross(u,v):
    a,b,c = u
    d,e,f = v
    return b*f-c*e, c*d-a*f, a*e-b*d


def vertices(m):
    rows = tuple(ROW.values()) + ((-1,0,0),(0,-1,0),(0,0,-1))
    data = tuple(zip(rows,m+(0,0,0),strict=True))
    for (u,a),(v,b),(w,c) in combinations(data,3):
        det = dot(u,cross(v,w))
        if det:
            x = tuple(Q(a*j+b*k+c*l,det) for j,k,l in
                      zip(cross(v,w),cross(w,u),cross(u,v),strict=True))
            if all(dot(y,x) <= bnd for y,bnd in data):
                yield x


def main():
    def values(first):
        return tuple(row[0] for row in limits(first).values())
    route, last = values(0), values(3)
    require(route == (Q(2,3),Q(97,60),Q(87,32),4,Q(177,32),Q(2383,356),Q(63,16)), 'route')
    require(last == (Q(2,3),Q(97,60),Q(1961,412),4,Q(551,90),Q(2383,356),Q(4345,436)), 'last')
    require(ceiling(route)==Q(63,16) and ceiling(last)==Q(377,60), 'thresholds')
    equal = min(Q(3)*x/len(g.members(s)) for s,x in zip(S,route,strict=True))
    require(equal == 2, 'equal payments')
    proposal = (Q(1,2),1,Q(5,2))
    require(all(dot(ROW[s],proposal)<last[s-1] for s in S),'terminal offer')
    require(dynamic(proposal)==(1,0), 'four should fail once on the route')
    require(dynamic(proposal,1)==(0,0),'unavoidable payment')
    require(dynamic((Q(2,3),)*3)[1]>0,'equal ceiling fails strictness')
    require(dynamic((Q(1,2),1,Q(39,16)))==(0,1),'boundary')
    require(dynamic((Q(1,2),1,Q(39,16)-Q(1,10**6)))==(0,0),'interior')
    overlap=(5,5,3,5,3,8,9)
    require(ceiling(overlap)==6,'overlapping cover')
    tests=(route,last,overlap,*product((1,3),repeat=7))
    for m in tests:
        require(ceiling(m)==max(map(sum,vertices(m))), 'vertex and cover disagreement')
    n=ok=0
    for x in product((0,Q(1,2),Q(2,3),1,2,4),repeat=3):
        check=all(g.total(s,x)<route[s-1] for s in S)
        require((dynamic(x)==(0,0))==check,'plan and charge bounds disagree')
        n+=1
        ok+=check
    print('Strict charges. State minima by coalition, ABC bit masks 1,2,4')
    for s,(x,t,m) in limits(0).items():
        print('Group',s,'margin',x,'date',t+1,'migrants',m,'final only',last[s-1])
    print('Route',ceiling(route),'equal',equal,'final only',ceiling(last))
    print('ASSESSMENT_OK',len(tests),'cover tests',n,'fee vectors checked',ok,'strict')


if __name__ == '__main__':
    main()
