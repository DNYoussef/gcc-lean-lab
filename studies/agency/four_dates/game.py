"""Deterministic four-date coalition game with one terminal contest lottery.
All values are date-zero units. Standard library only. Inputs are examples.
"""
from fractions import Fraction as Q

# A, B, C are strategic blocs. Residents have protected income but no moves.
FLOW = ((6, 5, 4), (10, 8, 6), (13, 11, 9))
POWER = ((2, 2, 1), (8, 4, 2), (10, 7, 5), (12, 9, 6))
# Migration cost at date 2, then private production by location at date 3.
MOVE = (7, 5, 5)
HOME, AWAY, BACK = (18, 16, 14), (32, 20, 24), (28, 23, 15)
RETURN_POWER = (8, 5, 4)
PRIZE = (18, 40, 37, 34)
BASE = (5, 4, 10, 16)
LOSS = 6
REVENUE = (8, 14, 18, 20)
MIN_DIVIDEND = 2
ALL = range(8)
GROUPS = range(1,8)

def members(mask):
    return tuple(i for i in range(3) if mask & (1 << i))

def total(mask, vec):
    return sum(vec[i] for i in members(mask))

def terminal(mask):
    # At the last date a prior migrant can remain away or return peacefully.
    return tuple(max(AWAY[i], BACK[i]) if i in members(mask) else HOME[i]
                 for i in range(3))

def peace(eligible=7):
    # Strict individual best choices in this separable peaceful subgame.
    migrate = sum(1 << i for i in members(eligible)
                  if max(AWAY[i], BACK[i]) - MOVE[i] > HOME[i])
    path = {(3,m): terminal(m) for m in ALL}
    for t in (2,1,0):
        nxt = path[t+1, migrate if t==2 else 0]
        path[t,0] = tuple(FLOW[t][i] + nxt[i] -
                         (MOVE[i] if t==2 and i in members(migrate) else 0)
                         for i in range(3))
    return migrate,path

def strength(t, m, boost=1):
    # Potential power on return, regardless of the peaceful plan.
    return tuple(x + (boost*RETURN_POWER[i] if t==3 and i in members(m) else 0)
                 for i,x in enumerate(POWER[t]))

def contest(t,m,g,b,v,keep,boost):
    power=strength(t,m,boost)
    attack=total(g,power)
    prob=Q(attack,sum(power)+BASE[t]+4*b)
    prize=prob*PRIZE[t] - (1-prob)*LOSS*len(members(g))
    # A pair specifies retained fractions separately on success and failure.
    win,lose=keep if isinstance(keep,tuple) else (keep,keep)
    return prize,prize+(prob*win+(1-prob)*lose)*v

def rows(t,b,keep=Q(3,4),boost=1,eligible=7):
    _,path=peace(eligible)
    for m in (ALL if t==3 else (0,)):
        if m & ~eligible:
            continue
        for g in GROUPS:
            v=total(g,path[t,m])
            yield (v-max(contest(t,m,g,b,v,keep,boost)),m,g)

def solve(keep=Q(3,4),boost=1,eligible=7):
    # Strict deterrence in every subgame, including off-path locations.
    for t in range(4):
        cap=REVENUE[t]-2*MIN_DIVIDEND
        worst=lambda b:min(rows(t,b,keep,boost,eligible))
        best=next((b for b in range(cap+1) if worst(b)[0]>0),None)
        yield best,worst(0),worst(cap if best is None else best)

def best_plan(t, m, g, budget, keep=Q(3,4), boost=1, eligible=7):
    """Maximal payoff when members deviate together until termination.
    Nonmembers follow the peaceful strategy. No welfare transfers to outsiders.
    A contest ends the game and pays a reduced-form retained franchise.
    """
    migrate,path=peace(eligible)
    stake=total(g,path[t,m])
    choices=list(contest(t,m,g,budget[t],stake,keep,boost))
    if t==3:
        for returning in ALL:
            if returning & ~(m & g):
                continue
            choices.append(sum((BACK[i] if i in members(returning) else
                                AWAY[i] if i in members(m) else HOME[i])
                               for i in members(g)))
    elif t==2:
        for movers in ALL:
            if movers & ~(g & eligible):
                continue
            dest=movers | (migrate & ~g)
            choices.append(total(g,FLOW[t])-total(movers,MOVE)
                           + best_plan(3,dest,g,budget,keep,boost,eligible))
    else:
        choices.append(total(g,FLOW[t])+best_plan(t+1,0,g,budget,keep,boost,eligible))
    return max(choices)

