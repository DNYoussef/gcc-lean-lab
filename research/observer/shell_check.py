"""Independent fixed-radius check in ordinary polar angle. Run with SymPy."""
import sympy as s

if not __debug__:
    raise SystemExit("Assertions must be enabled")

u, r, theta, phi, x = s.symbols("u r theta phi x", positive=True)
m = s.Function("m")(u)
v = s.Symbol("v")
coords = (u, r, theta, phi)
g = s.Matrix([[2*m/r-1, -1, 0, 0], [-1, 0, 0, 0],
              [0, 0, r**2, 0], [0, 0, 0, r**2*s.sin(theta)**2]])
inv = g.inv()


def radial(i, j):
    return sum(inv[1, k]*(g[k, i].diff(coords[j]) + g[k, j].diff(coords[i])
                          - g[i, j].diff(coords[k]))/2 for k in range(4))


# World sheet in retarded time, then raise with its induced metric.
axes = (0, 2, 3)
second = s.Matrix([[-radial(i, j)/x for j in axes] for i in axes])
mixed = (g.extract(axes, axes).inv()*second).subs(m.diff(u), v)
jump = (mixed.subs(m, r*(1-x**2)/2) -
        mixed.subs({v: 0, m: 0, x: 1})).applyfunc(s.factor)
stress = r**2/2*(s.eye(3)*jump.trace()-jump)
energy = r*(1-x)
pressure = r*((1-x)**2/(4*x)-v/(2*x**3))
assert (stress-s.diag(-energy, pressure, pressure)).applyfunc(s.simplify).is_zero_matrix
assert s.simplify((energy-pressure)*4*x**3/r - (x**2*(1-x)*(5*x-1)+2*v)) == 0
assert s.simplify(energy-energy**2/(2*r)-r*(1-x**2)/2) == 0
lapse = s.sqrt(1-2*m/r)
assert s.simplify(energy.subs(x, lapse).diff(u)/lapse-m.diff(u)/lapse**2) == 0

# Three input scales, same external loss. Include retained conversion heat.
for p in (0, s.Rational(1, 2), 1):
    gap = 2/(2-s.S(p))
    assert gap*(1-p/s.S(2)) == 1
    for f in (0, s.Rational(1, 2), 1):
        proper = 8*(1-s.sqrt(1-2*(3-f)/s.S(8)))
        draw = 4-proper-f+s.S(f)/4
        reserve = 4-s.S.Half-gap-draw
        assert draw >= 0 and reserve >= 0
        assert s.simplify(proper-(s.S.Half+gap*p/2+1-f+s.S(f)/4+reserve)) == 0

# Use direct derivatives, rather than the formal closed form.
curve = u**2*(3-2*u)
# Check the independent surface stress at the midpoint, using exact arithmetic.
# The continuous bound over the full pulse is checked in Lean.
for duration in (1, 10, 11, 32):
    mass = 3-curve.subs(u, s.S.Half)
    speed = -curve.diff(u).subs(u, s.S.Half)/duration
    sample = {r: 8, v: speed, x: s.sqrt(1-mass/4)}
    margin = (energy-pressure).subs(sample)
    assert bool(margin >= 0) == (duration >= 11)

index = curve*curve.diff(u, 2)/curve.diff(u)**2
ratio = index.subs(u, s.Rational(1, 4))/index.subs(u, s.Rational(1, 3))
assert (s.S(102)/98)**4 < ratio <= (s.S(103)/97)**4
print("EXAMPLES_PASS")
