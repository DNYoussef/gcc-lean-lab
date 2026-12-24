"""Exact E8 quartic measurement checks. Python 3.10+, standard library."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement as words, product
from math import comb, prod
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Run without -O so assertions are active.")

axes = range(8)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def roots():
    # Divide each representative by sqrt(8) for unit length.
    for i, j in combinations(axes, 2):
        for sign in (2, -2):
            row = [0] * 8
            row[i], row[j] = 2, sign
            yield tuple(row)
    for tail in product((1, -1), repeat=7):
        if prod(tail) == 1:
            yield (1, *tail)


def rotation(code):
    # Rows of 125 times the rotation. Left multiply by three layers
    # of disjoint plane rotations, omitting a factor 1/5 per layer.
    m = [[int(i == j) for j in axes] for i in axes]
    for bit in (1, 2, 4):
        for i in axes:
            j = i ^ bit
            if i < j:
                code, digit = divmod(code, 4)
                a, b = ((3, 4), (4, 3), (3, -4), (4, -3))[digit]
                assert a*a + b*b == 25
                x, y = m[i], m[j]
                m[i] = [a*r - b*s for r, s in zip(x, y)]
                m[j] = [b*r + a*s for r, s in zip(x, y)]
    assert code == 0
    for i, j in product(axes, repeat=2):
        assert dot(m[i], m[j]) == 125**2 * (i == j)
    return m


def check_geometry(lines):
    assert len(set(lines)) == len(lines) == 120
    for i, x in enumerate(lines):
        assert dot(x, x) == 8 and next(v for v in x if v) > 0
        for j, y in enumerate(lines):
            g = dot(x, y)
            assert g**4 == 16*g*g + 3072*(i == j)
    # Number of matching coordinate pairings divided by 8 for unit lines.
    for w in words(axes, 6):
        counts = [w.count(i) for i in axes]
        pairs = 0 if any(n % 2 for n in counts) else prod(
            prod(range(1, n, 2)) for n in counts)
        assert sum(prod(x[j] for j in w) for x in lines) == 64*pairs


def coefficient(d):
    # Six times the fully symmetric tensor for radius squared times x'Dx.
    return [d[8*i+j]*(k == l) + d[8*i+k]*(j == l) + d[8*i+l]*(j == k)
            + d[8*j+k]*(i == l) + d[8*j+l]*(i == k) + d[8*k+l]*(i == j)
            for i, j, k, l in product(axes, repeat=4)]


def gains(lines):
    # Seven diagonal differences, 28 symmetric pairs, then the identity.
    basis = [[(int(i == t) - int(i == 7)) * (i == j)
              for i, j in product(axes, repeat=2)] for t in range(7)]
    for i, j in combinations(axes, 2):
        basis.append([int(p in ((i, j), (j, i))) for p in product(axes, repeat=2)])
    basis.append([int(i == j) for i, j in product(axes, repeat=2)])
    tensors = list(map(coefficient, basis))
    squares = [[a*b for a in x for b in x] for x in lines]
    outputs = [[dot(d, s) for s in squares] for d in basis]
    for i, j in words(range(36), 2):
        original = dot(basis[i], basis[j])
        lifted = Fraction(dot(tensors[i], tensors[j]), 36)
        measured = Fraction(dot(outputs[i], outputs[j]), 64)
        assert lifted == (2 if i < 35 else Fraction(10, 3)) * original
        assert measured == (3 if i < 35 else 15) * original
    assert Fraction(dot(outputs[0], outputs[0]), 64) == 6
    assert Fraction(dot(tensors[0], tensors[0]), 36) == 4
    assert Fraction(dot(outputs[-1], outputs[-1]), 64) == 120
    assert Fraction(dot(tensors[-1], tensors[-1]), 36) == Fraction(80, 3)
    assert 120 / Fraction(80, 3) != Fraction(3, 2)


def minor(points, ids):
    matrix = [[x[i]*x[j]*x[k]*x[l] % 1009 for i, j, k, l in words(axes, 4)]
              for x in (points[i] for i in ids)]
    assert len(matrix) == len(matrix[0]) == comb(11, 4) == 330
    # Gaussian elimination from the last column, tracking row exchanges.
    result = 1
    while matrix:
        n = len(matrix)
        k = next((i for i in reversed(range(n)) if matrix[i][-1]), None)
        if k is None:
            return 0
        if k != n-1:
            matrix[k], matrix[-1] = matrix[-1], matrix[k]
            result = -result
        pivot = matrix.pop()
        result = result * pivot[-1] % 1009
        inv = pow(pivot.pop(), -1, 1009)
        for i, row in enumerate(matrix):
            t = row.pop() * inv % 1009
            if t:
                matrix[i] = [(x - t*y) % 1009 for x, y in zip(row, pivot)]
    return result


def main():
    lines = list(roots())
    check_geometry(lines)
    gains(lines)
    print("PASS 1716 sixth moments, 14400 Gram entries and 666 basis products")
    stack = lines.copy()
    for code in (0x123456, 0xabcdef, 0x314159):
        m = rotation(code)
        stack.extend(tuple(dot(row, x) for row in m) for x in lines)
    record = json.loads(Path(__file__).with_name("minor.json").read_text("ascii"))
    ids = record["rows"]
    assert len(ids) == len(set(ids)) == 330
    assert all(type(i) is int and 0 <= i < 480 for i in ids)
    assert minor(lines*4, ids) == 0
    assert minor(stack, ids[:-1] + [ids[0]]) == 0
    print("PASS repeated views and duplicated row both give zero")
    assert minor(stack, ids) == record["det"] == 40
    print("PASS rank 330, determinant 40 modulo 1009")


if __name__ == "__main__":
    main()
