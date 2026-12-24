"""Check V016 using the original coefficients and frozen binary endpoints."""
import csv
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
V = HERE.parent / "More clocks"
AUDIT = HERE.parent / "Clock pricing review"


def check(ok, message):
    if not ok:
        raise ValueError(message)


def rows(path):
    with path.open(encoding="ascii", newline="") as f:
        return [r for r in csv.DictReader(f) if r["id"] == "V016"]


def main():
    item, = rows(V / "Inputs.csv")
    k,m,n,a,b,y = [F(item[key]) for key in ("k","m","n","a","b","y0")]
    check((k,m,n,a,b,y) == tuple(map(F,("1/3","-3","-9/10","4/3","1","1"))), "input")
    base = 1 + (1-n)*k/(m+1)*(b**int(m+1) - a**int(m+1))
    check(y == 1 and base == F(827,960), "power base")
    left, right = F(0), F(1)
    target = base**10
    for _ in range(140):
        middle = (left+right)/2
        if middle**19 <= target:
            left = middle
        else:
            right = middle
    check(0 < left and left**19 <= target <= right**19, "root enclosure")
    errors = {}
    records = rows(V / "Trials.csv")
    for chart in (7,49):
        row, = [r for r in records if r["chart"]==str(chart) and r["steps"]=="2"]
        endpoints = [F(float(row[k])) for k in ("literal","reduced")]
        low = max(max(left-x, x-right, 0) for x in endpoints)*10**6/right
        high = max(max(abs(left-x),abs(right-x)) for x in endpoints)*10**6/left
        check(row["passed"]=="1" and 0 <= low <= high <= 1, "both pass")
        errors[chart] = low,high
        print(f"V016 {chart}/2 error between {int(low*10**9)/10**9:.9f} "
              f"and {(1+int(high*10**9))/10**9:.9f} ppm")
    check(errors[49][1] < errors[7][0], "wrong raw error order")
    try:
        check(errors[7][1] <= errors[49][0], "swapped error order")
    except ValueError:
        print("REJECTED_SWAPPED_V016_ERRORS")
    else:
        raise AssertionError("accepted false error order")
    literal, = [r for r in rows(AUDIT/"Minima.csv") if r["bill"]=="literal"]
    check(literal["price"]=="637" and literal["tied_keys"]=="7/2 49/2", "recorded optima")
    check(5+44*2 == 93 and 8+9 == 17 and 93+32*17 == 637, "literal fee")
    print("V016_PHYSICAL_ERRORS_AND_RECORDED_MINIMUM_OK")


if __name__ == "__main__":
    main()
