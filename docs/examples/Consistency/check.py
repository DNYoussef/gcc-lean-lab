"""Reproduce the two public examples with exact rational arithmetic."""
from fractions import Fraction as Q
from itertools import product


def require(ok, why):
    if not ok:
        raise ValueError(why)


def repair():
    tested = 0
    for b1,b2 in product(range(-2,3),repeat=2):
        for t1,t2,t3 in product(range(3),repeat=3):
            lows = (-t1,b1-t2,b2-t3)
            highs = (t1,b1+t2,b2+t3)
            possible = max(lows) <= min(highs)
            rows_pass = abs(b1)<=t1+t2 and abs(b2)<=t1+t3
            all_laws_pass = rows_pass and abs(b1-b2)<=t2+t3
            require(possible == all_laws_pass, "circuit tests differ from interval intersection")
            if possible:
                u = max(lows)
                require(abs(u)<=t1 and abs(b1-u)<=t2 and abs(b2-u)<=t3, "witness outside box")
            if (b1,b2,t1,t2,t3) in ((1,-1,1,0,0),(2,-2,1,1,1)):
                require(rows_pass and not possible, "row-only rule did not fail")
            tested += 1
    # For targets +/-2 the difference law needs 4 and has budget 2*dilation.
    for dilation in (Q(1),Q(3,2),Q(199,100),Q(2),Q(5,2)):
        lower = max(-dilation,2-dilation,-2-dilation)
        upper = min(dilation,2+dilation,-2+dilation)
        require((lower<=upper) == (dilation>=2), "dilation threshold")
    u,v,w = 0,2,-2
    require((u+v,u+w) == (2,-2) and max(abs(i) for i in (u,v,w)) == 2,
            "published boundary witness")
    for dilation in (Q(0),Q(1),Q(10),Q(1000)):
        require(max(-dilation,1,-1) > min(dilation,1,-1), "zero-budget circuit")
    print("BOX_OK",tested,"systems; raw equations alone fail with zero or positive tolerances")


def odds(p):
    return p/(1-p)


def bayes(p, alpha, beta):
    return alpha*p/(alpha*p+beta*(1-p))


def calibration():
    a,b,c,eta = Q(1,3),Q(2,3),Q(1,2),Q(1,3)
    need_lo,need_hi = odds(c*b)/odds(b), odds(c*a)/odds(a)
    require((need_lo,need_hi) == (Q(1,4),Q(2,5)), "endpoint ratio calculation")
    require(need_lo*need_hi == Q(1,10) < eta**2, "unclipped midpoint comparison")
    candidate = eta
    factors = [max(candidate/v,v/candidate) for v in (need_lo,need_hi)]
    require(factors == [Q(4,3),Q(6,5)], "clipped worst error")
    # On a grid covering the feasible ratio interval use actual pairs of
    # state-conditional event probabilities in [eta,1].
    priors = [a+(b-a)*i/10 for i in range(11)]
    for j in range(31):
        ratio = eta+(1/eta-eta)*j/30
        alpha, beta = (ratio,Q(1)) if ratio<=1 else (Q(1),1/ratio)
        distortions = []
        for p in priors:
            ratio_to_target = odds(bayes(p,alpha,beta))/odds(c*p)
            distortions.append(max(ratio_to_target,1/ratio_to_target))
        worst = max(distortions)
        require(worst == max(distortions[0],distortions[-1]), "interior prior exceeds endpoints")
        require(worst >= Q(4,3) and (worst == Q(4,3)) == (ratio==eta), "clipped optimum")
        require(distortions[-1] == 4*ratio, "high-prior error factor")
    require(bayes(a,candidate,1) == Q(1,7) and bayes(b,candidate,1) == Q(2,5),
            "direct conditioning")
    require(bayes(Q(1,2),candidate,1)==Q(1,4), "single-prior counterexample")
    require(all((bayes(p,candidate,1)==c*p) == (p==Q(1,2)) for p in priors),
            "exact only at one half on checked grid")
    # With a looser lower bound on event probabilities, conditioning separately
    # at each endpoint is physically admissible and reproduces both targets.
    for p,likelihood in ((a,need_hi),(b,need_lo)):
        require(likelihood>=Q(1,4) and bayes(p,likelihood,1) == c*p,
                "changed prior-specific model")
    print("CALIBRATION_OK odds factors 6/5 and 4/3; only grid prior 1/2 is exact")


if __name__ == "__main__":
    repair()
    calibration()
    print("CONSISTENCY_OK")
