"""Independent tensor check in polar angle rather than equal-area coordinates."""
from fractions import Fraction as F
import itertools
import sympy as sp

if not __debug__:
    raise SystemExit("assertions disabled")

u, r, theta, phi = coords = sp.symbols("u r theta phi", real=True)
m = sp.Function("m")(u)
g = sp.diag(2*m/r-1, 0, r**2, r**2*sp.sin(theta)**2)
g[0,1] = g[1,0] = -1
gi = g.inv()
indices = range(4)
C = {(i,j,k): sp.simplify(sum(gi[i,l]*(g[l,j].diff(coords[k]) +
     g[l,k].diff(coords[j]) - g[j,k].diff(coords[l])) for l in indices)/2)
     for i,j,k in itertools.product(indices, repeat=3)}

def ricci(i,j):
    return sp.simplify(sp.trigsimp(sum(
        C[k,i,j].diff(coords[k]) - C[k,i,k].diff(coords[j]) +
        sum(C[k,i,j]*C[l,k,l] - C[l,i,k]*C[k,j,l] for l in indices)
        for k in indices)))

Ric = sp.Matrix(4,4,ricci)
G = Ric - sp.trace(gi*Ric)*g/2
assert sp.simplify(G - sp.diag(-2*m.diff(u)/r**2,0,0,0)) == sp.zeros(4)
assert G[0,0] != 2*m.diff(u)/r**2
T = gi*G
for j in indices:
    assert sp.simplify(sum(T[i,j].diff(coords[i]) + sum(
        C[i,i,k]*T[k,j] - C[k,i,j]*T[i,k] for k in indices) for i in indices)) == 0

def mass(b, gap, p, t):
    return b+gap-gap*(1-p/2)*t**2*(3-2*t)

def ratio(M, x, y):
    return (1-2*M/x)/(1-2*M/y)

def decode(q,x,y):
    return (1-q)/(2*(1/x-q/y))

grid=[F(k,16) for k in range(17)]
for p,t in itertools.product(grid,repeat=2):
    gap=2/(2-p)
    M=mass(3-gap,gap,p,t)
    assert M==3-t**2*(3-2*t)
    assert 1<=gap<=2 and 2<=M<=3
    for x,y in [(F(8),F(12)),(F(8),F(801,100)),(F(21),F(30))]:
        assert decode(ratio(M,x,y),x,y)==M
for p in grid:
    a,b=(mass(F(1),F(2),p,t) for t in (F(0),F(1)))
    assert 2-2*(a-b)/2==p
assert ratio(F(3),F(8),F(12))==F(1,2)
assert ratio(F(2),F(8),F(12))==F(3,4)
print("EXAMPLES_PASS 16 tensor entries, 4 divergence components, 289 parameter/time pairs, 867 ratio inversions")
