"""Exact integer outward bounds for the frozen positive power-ODE task endpoints."""
import argparse
import csv
import hashlib
import io
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
INPUT_SHA = "7d228a535a27273045e5d69e71a92c7e5e8e8002b7ee7ffe83c49acd2770d916"
DIGITS = 145
UNIT = 10**DIGITS
PPM = F(1, 10**6)


def require(test, message):
    if not test:
        raise ValueError(message)


def floor_root(target, degree):
    if target < 2 or degree == 1:
        return target
    guess = 1 << ((target.bit_length() + degree - 1) // degree)
    while True:
        new = ((degree - 1)*guess + target // guess**(degree-1)) // degree
        if new >= guess:
            return guess
        guess = new


@lru_cache(maxsize=None)
def power(x, exponent):
    """Enclose x**exponent on the decimal lattice, checking integer witnesses."""
    require(x > 0, "positive branch required")
    value = x**exponent.numerator
    degree = exponent.denominator
    numerator = value.numerator * UNIT**degree
    denominator = value.denominator
    root = floor_root(numerator//denominator, degree)
    left = root**degree * denominator
    require(left <= numerator < (root+1)**degree * denominator, "invalid root witness")
    return F(root, UNIT), F(root + (left != numerator), UNIT)


def endpoint(k, m, n, a, b, y0):
    require(min(a,b,y0) > 0, "physical inputs outside positive branch")
    p, r = 1+m, 1-n
    require(p and r, "only nonlogarithmic powers in this grid")
    initial = power(y0,r)
    at_a, at_b = power(a,p), power(b,p)
    diff = at_b[0]-at_a[1], at_b[1]-at_a[0]
    z1, z2 = r*k/p*diff[0], r*k/p*diff[1]
    base = initial[0]+min(z1,z2), initial[1]+max(z1,z2)
    # d(y**r)/dx = r*k*x**(p-1) has fixed sign, including reverse traversal.
    margin = min(base[0],initial[0])
    require(margin > 0, "physical branch reached or cannot exclude zero")
    e = 1/r
    lower,upper = base if e>0 else reversed(base)
    return power(lower,e)[0], power(upper,e)[1], margin


def fixed(x):
    units = x*UNIT
    require(units.denominator == 1 and units >= 0, "off decimal grid")
    q,r = divmod(units.numerator, UNIT)
    return f"{q}.{r:0{DIGITS}d}"


def classify(value, lower, upper):
    if (1-PPM)*upper <= value <= (1+PPM)*lower:
        return True
    if value < (1-PPM)*lower or value > (1+PPM)*upper:
        return False
    raise ValueError("physical threshold unresolved by reference enclosure")


def controls():
    require(power(F(16,81), F(-3,4)) == (F(27,8),)*2, "negative fractional power")
    lo,hi = power(F(2), F(1,2))
    require(lo**2 < 2 < hi**2 and hi-lo == F(1,UNIT), "nonrational root enclosure")
    a,b = F(1),F(3,2)
    require(endpoint(F(1),F(0),F(2),a,b,F(1))[:2] == (F(2),)*2, "forward solution")
    require(endpoint(F(1),F(0),F(2),b,a,F(2))[:2] == (F(1),)*2, "reverse solution")
    try:
        endpoint(F(1),F(0),F(2),a,F(3),F(1))
    except ValueError as exc:
        require("zero" in str(exc), "wrong failure on crossed pole")
    else:
        raise ValueError("crossed physical pole accepted")
    require(classify(1+PPM,F(1),F(1)), "inclusive upper threshold")
    require(not classify(1+PPM+F(1,UNIT),F(1),F(1)), "outside threshold")
    try:
        classify(1+PPM,F(1)-F(1,UNIT),F(1)+F(1,UNIT))
    except ValueError as exc:
        require("unresolved" in str(exc), "wrong uncertainty failure")
    else:
        raise ValueError("unresolved threshold assigned")

def certify(path):
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == INPUT_SHA, "frozen input mismatch")
    rows = list(csv.DictReader(io.StringIO(data.decode("ascii"))))
    require([r["id"] for r in rows] == [f"U{i:03}" for i in range(1,193)], "coverage/order")
    out = io.StringIO()
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(["id","lower","upper"])
    margins, widths = [], []
    for row in rows:
        lo,hi,margin = endpoint(*(F(row[k]) for k in ("k","m","n","a","b","y0")))
        require(0 < lo <= hi and hi-lo < F(1,10**142), "coarse or invalid reference")
        margins.append((margin,row["id"]))
        widths.append(((hi-lo)*UNIT,row["id"]))
        writer.writerow([row["id"],fixed(lo),fixed(hi)])
    minimum, task = min(margins)
    print("PHYSICAL_DOMAINS",len(rows),"minimum certified base exceeds",
          minimum.numerator*1000//minimum.denominator,"/1000 at",task)
    print("MAX_ENDPOINT_WIDTH",max(widths)[0],"units of 1e-"+str(DIGITS),"at",max(widths)[1])
    return out.getvalue().encode("ascii")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs", type=Path, default=HERE.parent/"Unseen coefficients"/"Inputs.csv")
    parser.add_argument("--write", action="store_true")
    options = parser.parse_args()
    controls()
    output = certify(options.inputs)
    filename = HERE/"Reference.csv"
    if options.write:
        filename.write_bytes(output)
    else:
        require(filename.read_bytes() == output, "stored certificate differs")
    print("REFERENCE_SHA256",hashlib.sha256(output).hexdigest())
    print("POLE_AND_THRESHOLD_CONTROLS_OK")
    print("UNSEEN_REFERENCE_OK")


if __name__ == "__main__":
    main()
