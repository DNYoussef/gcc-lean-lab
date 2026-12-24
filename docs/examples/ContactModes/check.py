"""Exact finite contact geometry. Standard library only."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def require(ok, message):
    if not ok:
        raise ValueError(message)


def roots():
    # Use twice each coordinate, so all input values are integers.
    sparse = []
    for i, j in combinations(range(8), 2):
        for u, v in product((-2, 2), repeat=2):
            row = [0] * 8
            row[i], row[j] = u, v
            sparse.append(tuple(row))
    dense = [x for x in product((-1, 1), repeat=8) if x.count(-1) % 2 == 0]
    require((len(sparse), len(dense)) == (112, 128), "root types")
    return sparse + dense


def geometry(points):
    all_points = set(points)
    require(len(all_points) == 240, "240 distinct roots")
    require(all(tuple(-a for a in x) in all_points for x in points), "antipodal pairs")
    for i, j, k, l in product(range(8), repeat=4):
        multiplicities = sorted(Counter((i, j, k, l)).values())
        actual = sum(x[i]*x[j]*x[k]*x[l] for x in points)
        expected = 36 if multiplicities == [4] else 12 if multiplicities == [2, 2] else 0
        require(actual == 16 * expected, "fourth moment")
    for i, j in product(range(8), repeat=2):
        require(sum(x[i]*x[j] for x in points) == 240 * (i == j), "second moment")

    samples = [x for x in points if next(a for a in x if a) > 0]
    require(len(samples) == 120, "representative count")
    gram = []
    for x in samples:
        row = []
        for y in samples:
            dot = sum(a*b for a,b in zip(x,y))
            require(dot % 4 == 0, "integral physical dot")
            row.append(dot//4)
        gram.append(row)
    # Restrict C to odd and even functions, O to even functions. Each index
    # here represents both x and -x. O cancels on odd functions.
    G = [[2*d for d in row] for row in gram]
    H = [[2*d*d for d in row] for row in gram]
    opposite = [tuple(-a for a in x) for x in samples]
    for i, row in enumerate(gram):
        orthogonal = {point for point in points
                      if sum(a*b for a,b in zip(samples[i],point)) == 0}
        require(len(orthogonal) == 126, "physical orthogonality degree")
        require(row[i] == 2 and row.count(2) == 1 and row.count(-2) == 0, "norm and pairs")
        require(sum(abs(d) == 1 for d in row) == 56 and 2*row.count(0) == 126,
                "graph degrees")
        require(sum(H[i]) == 120, "constant eigenvalue")
        for j, d in enumerate(row):
            identity = int(i == j)
            even_c, odd_c = int(abs(d) == 1), d*int(abs(d) == 1)
            plus, minus = int(samples[j] in orthogonal), int(opposite[j] in orthogonal)
            even_o = plus+minus
            require(plus-minus == 0, "odd orthogonality action")
            require(G[i][j] == 4*identity + 2*odd_c, "odd contact action")
            require(H[i][j] == 8*identity + 2*even_c, "even contact action")
            require(even_o == 2 - 2*identity - 2*even_c, "even orthogonality action")
            # Symmetric Gram matrices: row i dot row j is entry ij of their square.
            require(sum(a*b for a,b in zip(G[i],G[j])) == 60*G[i][j], "linear Gram square")
            require(sum(a*b for a,b in zip(H[i],H[j])) == 24*H[i][j]+96,
                    "quadratic Gram square")
    odd, odd_remainder = divmod(sum(row[i] for i,row in enumerate(G)),60)
    free, even_remainder = divmod(sum(row[i] for i,row in enumerate(H))-120,24)
    require(odd_remainder == even_remainder == 0, "nonintegral dimension")
    dims = (odd, 120-odd, 1, free, 119-free)
    require(dims == (8,112,1,35,84), "multiplicities")
    # G eigenvalues 60 and 0 on the odd half. H eigenvalue 120 on
    # constants; 24 and 0 on their even complement, by the checked squares.
    odd_pairs = [((g-4)//2,0) for g in (60,0)]
    even_pairs = []
    for h, all_ones_eigenvalue in ((120,240),(24,0),(0,0)):
        c = (h-8)//2
        even_pairs.append((c,all_ones_eigenvalue-2-2*c))
    return dims, odd_pairs+even_pairs


def rank_det(matrix):
    a = [[Fraction(x) for x in row] for row in matrix]
    n, cols = len(a), len(a[0])
    rank, det = 0, Fraction(1)
    for j in range(cols):
        pivot = next((i for i in range(rank,n) if a[i][j]), None)
        if pivot is None:
            continue
        if pivot != rank:
            a[rank], a[pivot] = a[pivot], a[rank]
            det = -det
        divisor = a[rank][j]
        det *= divisor
        a[rank] = [x/divisor for x in a[rank]]
        for i in range(rank+1,n):
            m = a[i][j]
            a[i] = [x-m*y for x,y in zip(a[i],a[rank])]
        rank += 1
        if rank == n:
            break
    return rank, det if rank == n == cols else 0


def isolated(matrix):
    rank = rank_det(matrix)[0]
    return [i for i in range(len(matrix))
            if rank_det([row+[int(i == j)] for j,row in enumerate(matrix)])[0] == rank]


def filters(pairs, lean_coefficients):
    affine = [[1,c,o] for c,o in pairs]
    full = [row+[c*o,o*o] for row,(c,o) in zip(affine,pairs)]
    require(isolated(affine) == [], "an affine selector exists")
    require(isolated(full) == list(range(5)), "joint selectors incomplete")
    require(rank_det(affine[2:])[1] != 0, "even points collinear")
    for deg in range(5):
        require(isolated([[c**j for j in range(deg+1)] for c,o in pairs])
                == (list(range(5)) if deg == 4 else []), "contact selector degree")
    orth = [[o**j for j in range(4)] for c,o in pairs]
    require(isolated(orth) == [2,3,4], "orthogonality-only isolation")
    weights = (-142,-518,30,315,315)
    require(all(sum(v*w for v,w in zip(col,weights)) == 0 for col in zip(*affine)),
            "affine obstruction")
    for m, row in enumerate(full):
        for i in range(5):
            require(sum(v*k[i] for v,k in zip(row,lean_coefficients)) == int(m == i),
                    "published fit misses requested selector")
    return rank_det(full)[1], rank_det(affine[2:])[1]


def run():
    dims, pairs = geometry(roots())
    require(pairs == [(28,0),(-2,0),(56,126),(8,-18),(-4,6)], "published mode coordinates")
    # Coefficient rows from E8Modes.fit. Columns: five possible requested modes.
    coefficients = [list(map(Fraction,row.split())) for row in (
        "1/15 14/15 0 0 0", "1/30 -1/30 0 0 0",
        "37/2835 -46/405 1/15120 -7/432 7/60",
        "1/11340 17/1620 1/15120 -1/432 -1/120",
        "-1/3780 -1/270 1/30240 1/864 1/360")]
    det, even_det = filters(pairs, coefficients)
    require((det,even_det) == (-1175731200,-2880), "published determinants")
    require([Fraction(o*(2+2*c+o),30240) for c,o in pairs] == [0,0,1,0,0],
            "worked constant filter")
    broken = [row[:] for row in coefficients]
    broken[2][1] *= -1
    try:
        filters(pairs, broken)
    except ValueError as e:
        require(str(e) == "published fit misses requested selector", "incorrect rejection")
    else:
        raise AssertionError("signed coefficient error escaped")
    print("REJECTED changed coefficient sign")
    print("ROOTS 240, contacts 56, orthogonal 126, mode dimensions", *dims)
    print("DETERMINANTS joint, even-affine", det, even_det)
    print("CONTACT_MODES_OK joint degree 2, contact degree 4, orthogonal alone isolates 3 of 5")


if __name__ == "__main__":
    run()
