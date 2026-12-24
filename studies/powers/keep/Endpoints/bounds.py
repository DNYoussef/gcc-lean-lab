"""Rational enclosures for positive-branch scalar power equations. No solver imports."""
import argparse
import csv
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from pathlib import Path

GRID = 10**90
WIDTH = F(1, 10**75)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


@lru_cache(maxsize=512)
def power_bounds(x, exponent, scale=GRID):
    """Enclose x**(p/q) on the 1/scale lattice by exact integer comparisons."""
    require(x > 0 and exponent > 0 and scale > 0, 'positive power domain')
    if x == 1:
        return F(1), F(1)
    p, q = exponent.numerator, exponent.denominator
    if q == 1:
        exact = x**p
        return exact, exact
    numerator = scale**q * x.numerator**p
    denominator = x.denominator**p
    target = numerator // denominator
    low = 0
    high = 1 << ((target.bit_length() + q - 1)//q)
    while high-low > 1:
        mid = (low+high)//2
        if mid**q <= target:
            low = mid
        else:
            high = mid
    require(low**q * denominator <= numerator < (low+1)**q * denominator,
            'integer root certificate failed')
    if low**q * denominator == numerator:
        return F(low,scale), F(low,scale)
    return F(low,scale), F(low+1,scale)


def data(row):
    k, m, n, a, b, y0 = (F(row[name]) for name in ('k','m','n','a','b','y0'))
    s, r = 1+m, 1-n
    require(min(k,s,r,a,b,y0)>0, 'requires k,s,r,a,b,y0 positive')
    return k,s,r,a,b,y0


def primitive(row, scale):
    k,s,r,a,b,y0 = data(row)
    start_low,start_high = power_bounds(a,s,scale)
    end_low,end_high = power_bounds(b,s,scale)
    base_low,base_high = power_bounds(y0,r,scale)
    c = k*r/s
    low = base_low + c*(end_low-start_high)
    high = base_high + c*(end_high-start_low)
    require(low > 0, 'positive branch not certified over the interval')
    return low,high


def bounds(row):
    """Given id,k,m,n,a,b,y0 as strings, return lower and upper Fractions."""
    low, high = primitive(row,GRID)
    r = 1-F(row['n'])
    ylow = power_bounds(low,1/r)[0]
    yhigh = power_bounds(high,1/r)[1]
    require(0 < ylow <= yhigh and yhigh-ylow < WIDTH, 'endpoint accuracy not certified')
    return ylow,yhigh


def check_bracket(row, low, high):
    """Raise both returned endpoints back to the ODE primitive on a finer grid."""
    meta = primitive(row,10**105)
    r = 1-F(row['n'])
    yl = power_bounds(low,r,10**105)
    yh = power_bounds(high,r,10**105)
    require(low > 0 and low <= high and yl[1] <= meta[0] and meta[1] <= yh[0],
            'endpoint bracket fails the integrated equation')


def controls(plant):
    # Two independently solvable synthetic controls separate fractional clock
    # and state powers, then reverse the same trajectory with its true state.
    case = dict(id='test',k='45/124',m='3/2',n='1/3',a='1',b='4',y0='1')
    for row,target in [(case,8),(dict(case,a='4',b='1',y0='8'),1)]:
        lo,hi = bounds(row)
        require(lo <= target <= hi, 'known rational endpoint lost')
        check_bracket(row,lo,hi)
    p = F(13,7)
    lo,hi = power_bounds(F(7,6),p)
    require(lo**7 <= F(7,6)**13 <= hi**7, 'irrational power control')
    try:
        bounds(dict(case,a='4',b='1',y0='1'))
    except ValueError as e:
        require('branch' in str(e), 'wrong domain failure')
    else:
        raise ValueError('unphysical reverse accepted')
    if plant:
        check_bracket(case,F(7),F(7))
    print('ENDPOINT_CONTROLS_OK known forward/reverse, irrational power, invalid branch')


def panel(inputs):
    with inputs.open(encoding='ascii',newline='') as f:
        rows=list(csv.DictReader(f))
    expected=product(map(F,('47/16','3','49/16','63/16','4','65/16')),
                     map(F,('29/20','33/20','12/5')),
                     ((F(1),F(4,3)),(F(4,3),F(1))))
    require(len(rows)==36, 'wrong number of panel rows')
    widths=[]
    for index,(row,(s,r,(a,b))) in enumerate(zip(rows,expected),1):
        require(row['id']==f'K{index:03}' and data(row)==(F(1,7),s,r,a,b,F(1)),
                'unexpected input or case ordering')
        lo,hi=bounds(row)
        check_bracket(row,lo,hi)
        widths.append(hi-lo)
    print('K_ENDPOINTS_OK',len(widths),'positive domains and two-sided brackets; each width < 1e-75')


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--inputs',type=Path,help='explicit frozen panel CSV (aggregate output only)')
    cli.add_argument('--plant',action='store_true',help='reject a false synthetic endpoint')
    options=cli.parse_args()
    controls(options.plant)
    if options.inputs:
        panel(options.inputs)
