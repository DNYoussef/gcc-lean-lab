"""Rational polynomial identities and assumption checks. No numerical solves."""
from fractions import Fraction as Q


def check(ok,why):
    if not ok:
        raise ValueError(why)


def product(a,b):
    return [sum(a[i]*b[d-i] for i in range(d+1)) for d in range(5)]


def local(q,r):
    # coefficients of z*(1+q*z/2)^(1-r/q), including q=0 by continuity
    u=[Q(0),Q(1)]
    for j in range(1,4):
        u.append(u[-1]*((2-j)*q-r)/(2*j))
    # log(1+q*u)/q minus log(1+r*z)/r, retaining through z^4
    power=[Q(1)]+[Q(0)]*4
    out=[Q(0)]*5
    for j in range(1,5):
        power=product(power,u)
        for k,p in enumerate(power):
            out[k]+=(-q)**(j-1)*p/j
        out[j]-=(-r)**(j-1)/j
    return out


def global_term(q,r,W0,S):
    W1=W0+r*S
    check(min(W0,W1)>0,"positive branch")
    if q==r or S==0:
        return Q(0)
    if 4*q==5*r:
        return -r**3*S**4*(W0+W1)/(1024*W0**2*W1**3)
    return (q-r)*(5*r-4*q)*S**3/(24*W0*W1**2)


def main():
    # Every coefficient through degree 4 has degree <= 3 in either parameter.
    # Four distinct samples per variable suffice by polynomial interpolation.
    for r in map(Q,(-2,0,1,3)):
        for q in map(Q,(-1,0,1,2)):
            a=local(q,r)
            check(a[:3]==[0,0,0],"consistency")
            check(a[3]==(q-r)*(5*r-4*q)/24,"cubic")
        check(local(5*r/4,r)[3:]==[0,-r**3/512],"second root")
        check(local(r,r)==[0]*5,"exact root")
    # q=0 and r=0 are actual logarithmic branches.
    check(local(Q(0),Q(1))[3]==Q(-5,24),"log state")
    check(local(Q(1),Q(0))[3]==Q(-1,6),"log solution")
    check(1-Q(9,5)*Q(3,10)/Q(7,8)**2>0,"U branch")
    for r in [Q(-7,6),Q(0),Q(8,5)]:
        for W in [Q(7,8),Q(9,8)]:
            for S in [Q(-1,5),Q(1,5)]:
                z=S/W
                A=1+r*z
                for q in (Q(1),5*r/4):
                    e=global_term(q,r,W,S)
                    expected=(-r**3*z**4*(1+A)/(1024*A**3) if 4*q==5*r else
                              (q-r)*(5*r-4*q)*z**3/(24*A**2))
                    check(e==expected,"normalization")
    # Falsifiers: abs(S) before branch and unit-start substitution.
    k,r,q=Q(1,4),Q(1),Q(2)
    check(global_term(q,r,2,-k)!=global_term(q,r,2,k),"lost direction")
    check(global_term(q,r,2,-k)!=global_term(q,r,1,-k),"lost starting value")
    try:
        global_term(Q(1),Q(-1),Q(1),Q(1))
    except ValueError as e:
        check(str(e)=="positive branch","bad reason")
    else:
        raise ValueError("accepted blowup")
    print("LOCAL_POLYNOMIALS_OK LOG_BRANCHES_OK SIGN_AND_SCALE_OK BLOWUP_REJECTED")


if __name__=="__main__":
    main()
