"""Second-date support calculation for Revision.earlySupport."""
from fractions import Fraction as Q
import game as g


def check(ok, what):
    if not ok:
        raise ValueError(what)


def outside_support():
    # Only current contest odds change. The outside capacity of four commits
    # as a block. Peaceful incomes and future choices remain unchanged.
    _,path = g.peace()
    def margins(G,b):
        v = g.total(G,path[1,0])
        force = g.total(G,g.POWER[1])
        total = sum(g.POWER[1])+g.BASE[1]+4*b
        loss = g.LOSS*len(g.members(G))
        def gap(add_n,add_d):
            prob = Q(force+add_n,total+add_d)
            return v-(Q(3,4)*v+prob*g.PRIZE[1]-(1-prob)*loss)
        base = gap(0,0)
        check(base==v-g.contest(1,0,G,b,v,Q(3,4),1)[1],'base contest')
        return base,gap(0,4),gap(4,4)
    at_one = [margins(G,1) for G in g.GROUPS]
    check(at_one[0]==(Q(14,11),Q(50,13),-Q(42,13)),'lead owner')
    check(all(min(m)>0 for m in at_one[1:]),'other six groups')
    def least(t,h):
        def safe(G,b):
            a,y,z = margins(G,b)
            return (1-t)*a + t*((1-h)*y+h*z) > 0
        return next(b for b in range(100) if all(safe(G,b) for G in g.GROUPS))
    cut = Q(13,46)
    row = [least(t,h) for t,h in [(0,0),(1,0),(1,1),(cut-Q(1,10000),1),(cut,1)]]
    check(row==[1,0,3,1,2],'support threshold and tie')
    print('Industrial budget, inactive/supports peace/supports bid/just below cut/at cut',*row)


if __name__ == '__main__':
    outside_support()
