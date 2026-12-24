"""Binary64 discrete menu. With no argument run synthetic controls only."""
import csv
from decimal import Decimal, localcontext
from fractions import Fraction
import io
import itertools
import math
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
LABELS = "-2 -1 -1/2 log 1/2 1 3/2 2 3 4".split()
POWERS = {s: None if s == "log" else float(Fraction(s)) for s in LABELS}
STEPS = (1, 2, 4, 8)


def decode(row):
    if row["kind"] not in ("I", "D"):
        raise ValueError("unknown kind")
    fields = "k m a b" if row["kind"] == "I" else "k m a b n y0"
    return {s: Fraction(row[s]) for s in fields.split()}


def skip_reason(data):
    # The separated state primitive is monotone over positive time.
    if min(data["a"], data["b"], data.get("y0", 1)) <= 0:
        raise ValueError("nonpositive initial domain")
    if "n" not in data or data["n"] == 1:
        return ""
    p, q = 1 + data["m"], 1 - data["n"]
    if p and p.denominator == q.denominator == 1:
        area = (data["b"] ** int(p) - data["a"] ** int(p)) / p
        endpoint = data["y0"] ** int(q) + q * data["k"] * area
    else:
        with localcontext() as ctx:
            ctx.prec = 96
            def dec(r):
                return Decimal(r.numerator) / Decimal(r.denominator)
            a, b = dec(data["a"]), dec(data["b"])
            area = ((b ** dec(p) - a ** dec(p)) / dec(p) if p else b.ln() - a.ln())
            start = dec(data["y0"]) ** dec(q)
            endpoint = start + dec(q * data["k"]) * area
            if abs(endpoint) < start * Decimal("1e-80"):
                raise ValueError("unresolved endpoint sign")
    if endpoint > 0:
        return ""
    return ("Positive solution diverges at or before the endpoint." if q < 0
            else "Solution reaches zero at or before the endpoint.")


def finite(x):
    if not math.isfinite(x):
        raise ValueError("nonfinite stage")
    return x


def chart(x, p):
    return finite(math.log(x) if p is None else x ** p)


def inverse(u, p):
    finite(u)
    if p is not None and u <= 0:
        raise ValueError("outside power chart")
    x = finite(math.exp(u) if p is None else u ** (1.0 / p))
    if x <= 0:
        raise ValueError("nonpositive inverse")
    return x


def derivative(x, p):
    return finite(1.0 / x if p is None else p * x ** (p - 1.0))


def evaluate(d, time, state, steps):
    t = POWERS[time]
    s = POWERS.get(state)
    calls = 0

    def slope(u, z=None):
        nonlocal calls
        x = inverse(u, t)
        y = inverse(z, s) if z is not None else None
        calls += 1
        rhs = finite(d["k"] * x ** d["m"])
        if y is not None:
            rhs = finite(rhs * y ** d["n"])
            rhs = finite(derivative(y, s) * rhs)
        return finite(rhs / derivative(x, t))

    try:
        start = chart(d["a"], t)
        h = finite((chart(d["b"], t) - start) / steps)
        if state == "none":
            total = 0.0
            for i in range(steps):
                total += slope(start + (i + 0.5) * h)
            return finite(h * total), calls
        z = chart(d["y0"], s)
        for i in range(steps):
            u = start + i * h
            mid = z + (0.5 * h) * slope(u, z)
            z += h * slope(start + (i + 0.5) * h, mid)
            result = inverse(z, s)
        return result, calls
    except (ArithmeticError, ValueError):
        return None, calls


def menu(data):
    d = {k: float(v) for k, v in data.items()}
    states = LABELS if "n" in d else ("none",)
    for time, state, steps in itertools.product(LABELS, states, STEPS):
        result, calls = evaluate(d, time, state, steps)
        changes = int(time != "1") + int(state not in ("none", "1"))
        yield time, state, steps, int(result is not None), ("" if result is None else repr(result)), calls, changes


def controls():
    integral = dict(k=2, m=1, a=4, b=1)
    assert evaluate(integral, "1", "none", 4) == (-15.0, 4)
    assert evaluate(dict(k=1, m=-2, a=1, b=2), "-1", "none", 1) == (0.5, 1)
    decay = dict(k=-4, m=0, a=1, b=2, y0=1, n=1)
    assert evaluate(decay, "1", "1", 1) == (None, 1)
    assert evaluate(decay, "1", "log", 1) == (math.exp(-4), 2)
    assert not skip_reason(decay)
    assert evaluate(dict(decay, k=1), "1", "1", 1) == (2.5, 2)
    estimate, calls = evaluate(dict(decay, k=1, n=2, b=1.5), "1", "-1", 1)
    assert abs(estimate - 2) <= 2 * math.ulp(2.0) and calls == 2
    assert evaluate(dict(decay, k=-1, n=0), "1", "1", 1) == (None, 2)
    assert skip_reason(dict(decay, k=1, n=2)).startswith("Positive")
    assert skip_reason(dict(decay, k=-1, n=0)).startswith("Solution")
    assert not skip_reason(dict(decay, n=Fraction(3,2), m=-1))
    for d, size in ((integral, 40), (decay, 400)):
        rows = list(menu(d))
        assert len({r[:3] for r in rows}) == len(rows) == size
        assert all(r[5] == r[2] * (2 if "n" in d else 1) for r in rows if r[3])
    print("TOY_CONTROLS_OK")


def run(write):
    tables = {name: io.StringIO() for name in ("menu", "skipped")}
    choices, skipped = (csv.writer(f) for f in tables.values())
    choices.writerow("id time state steps valid estimate calls changes".split())
    skipped.writerow(("id", "reason"))
    seen = set()
    with (HERE.parent / "cases.csv").open(newline="") as f:
        for row in csv.DictReader(f):
            key = row["id"]
            assert key not in seen
            seen.add(key)
            d = decode(row)
            reason = skip_reason(d)
            if reason:
                skipped.writerow((key, reason))
                continue
            for option in menu(d):
                choices.writerow((key, *option))
    for name, f in tables.items():
        dest = HERE / (name + ".csv")
        if write:
            with dest.open("x", newline="", encoding="ascii") as out:
                out.write(f.getvalue())
        assert dest.read_bytes() == f.getvalue().encode("ascii")
        print(name, len(f.getvalue().splitlines()) - 1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    controls()
    if sys.argv[1:] in (["--write"], ["--check"]):
        run(sys.argv[1] == "--write")
    elif sys.argv[1:]:
        raise SystemExit("Use no argument for toys, --write to generate or --check to verify.")

