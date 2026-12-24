"""Exact small controls for local Gram blocks and graphic flat kernels."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def determinant(matrix):
    a = [list(map(Q, row)) for row in matrix]
    value = Q(1)
    for j in range(len(a)):
        pivot = next((i for i in range(j,len(a)) if a[i][j]), None)
        if pivot is None:
            return Q(0)
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            value = -value
        value *= a[j][j]
        for i in range(j+1,len(a)):
            m = a[i][j] / a[j][j]
            for k in range(j+1,len(a)):
                a[i][k] -= m*a[j][k]
    return value


def minor(matrix, subset):
    return determinant([[matrix[i][j] for j in subset] for i in subset])


def shifted(matrix, t):
    return [[a+t*(i == j) for j,a in enumerate(row)] for i,row in enumerate(matrix)]


def sum_on_ones(matrix):
    return sum(map(sum,matrix))


def gram():
    for n in range(2,8):
        for k in range(2,n+1):
            matrix = [[1 if i == j else Q(-1,k-1) for j in range(n)] for i in range(n)]
            # All blocks pass. Symmetry makes a principal minor depend only on size.
            require(all(minor(matrix,range(i)) >= 0 for i in range(1,k+1)), "bad local block")
            require(minor(matrix, range(k)) == 0, "local equality")
            target = Q(n-k,k-1)
            good = shifted(matrix,target)
            require(all(minor(good,range(i)) >= 0 for i in range(1,n+1)), "repair failed")
            # e_j-e_0, j=1,...,n-1, span the perpendicular complement of ones.
            gain = Q(n,k-1)
            require(all(good[i][j]-good[i][0] == gain*((i==j)-(i==0))
                        for i in range(n) for j in range(1,n)), "perpendicular action")
            require(sum_on_ones(good) == 0, "upper endpoint")
            require(sum_on_ones(shifted(matrix,target-Q(1,4))) == -Q(n,4), "sharpness")
            # The count identity proves sufficiency for *any* compatible matrix.
            sets = list(combinations(range(n),k))
            for i in range(n):
                for j in range(n):
                    hits = sum(i in s and j in s for s in sets)
                    observed = Q(hits,comb(n-2,k-2))
                    require(observed == 1+target*(i==j), "averaging coefficients")
    print("GRAM_OK all 21 small n,k pairs; four-by-four quarter shift gives -1")


def flats(n, edges):
    # Close a subset by adding all edges within a connected component.
    closure, rank = {}, {}
    for mask in range(1 << len(edges)):
        parts = list(range(n))
        for i,(u,v) in enumerate(edges):
            if mask & (1 << i):
                old, new = parts[u], parts[v]
                parts = [new if x == old else x for x in parts]
        closed = sum(1 << i for i,(u,v) in enumerate(edges) if parts[u] == parts[v])
        closure[mask] = closed
        rank[closed] = n-len(set(parts))
    return sorted(rank,key=lambda f:(rank[f],f)), closure, rank


def graph_kernel(n, edges, q):
    indices, closure, rank = flats(n,edges)
    r = max(rank.values())
    weights = {}
    for f in reversed(indices):
        weights[f] = q**(r-rank[f])-sum(v for g,v in weights.items() if f & g == f)
    kernel = [[q**(r-rank[closure[f|g]]) for g in indices] for f in indices]
    for i,f in enumerate(indices):
        for j,g in enumerate(indices):
            require(kernel[i][j] == sum(v for h,v in weights.items() if (f|g)&h == f|g),
                    "join factorization")
    return indices, weights, kernel


def matroid():
    lo, hi = Q(3,2), Q(5,2)
    square = [(0,1),(1,2),(2,3),(3,0)]
    idx, weights, kernel = graph_kernel(4,square,lo)
    require(len(idx) == 12 and weights[0] == Q(3,8), "square uncontracted value")
    require(all(weights[1 << i] == Q(-1,4) for i in range(4)), "triangle contraction")
    edges = {1,2,4,8}
    negative = {}
    for size in range(1,6):
        for subset in combinations(range(len(idx)),size):
            value = minor(kernel,subset)
            if value < 0:
                negative[frozenset(idx[i] for i in subset)] = value
    expected = {frozenset({first,15} | {first|e for e in edges if e != first}): -Q(1,32)
                for first in edges}
    require(negative == expected, "all smallest negative minors")
    eighth = shifted(kernel,Q(1,8))
    require(all(minor(eighth,range(i)) > 0 for i in range(1,len(idx)+1)),
            "one eighth must give positive definite")
    require(determinant(shifted(kernel,Q(1,16))) < 0, "one sixteenth must fail")
    idx2, high_weights, _ = graph_kernel(4,square,hi)
    require(idx2 == idx and high_weights[0] == Q(21,8) and min(high_weights.values()) == Q(3,4), "square at 5/2")
    require(all(high_weights[e] == Q(3,4) for e in edges), "triangle contractions at 5/2")
    complete = list(combinations(range(4),2))
    require(max(flats(4,square)[2].values()) == max(flats(4,complete)[2].values()) == 3,
            "graph ranks")
    require(graph_kernel(4,complete,hi)[1][0] == Q(-3,8),
            "complete graph differs at same rank")
    ones = graph_kernel(4,square,Q(1))[2]
    require(all(x == 1 for row in ones for x in row), "boundary at 1")
    require(min(graph_kernel(4,square,Q(2))[1].values()) == 0, "boundary at 2")
    # The bottom-only test cannot be fooled by any simple graph on <=3 vertices
    # at this q; test every labeled graph, including isolated vertices.
    for n in (1,2,3):
        all_edges = list(combinations(range(n),2))
        for k in range(len(all_edges)+1):
            for subset in combinations(all_edges,k):
                weights_small = graph_kernel(n,subset,lo)[1]
                require((weights_small[0]>=0) == (min(weights_small.values())>=0),
                        "smaller bottom-only counterexample")
    for bad_rule, reason in ((weights[0]>=0, "uncontracted sign alone"),
                             (all(kernel[i][j]>=0 for i in range(12) for j in range(12)),
                              "entrywise sign alone")):
        require(bad_rule and min(weights.values())<0, "planted rule unexpectedly correct")
        print("REJECTED",reason)
    print("C4_OK 12 flats, 3/2 bottom=3/8, four contractions=-1/4, 5/2 minimum=3/4")
    print("SMALLEST_NEGATIVE_PRINCIPAL_MINORS at 3/2: four order-five minors with determinant -1/32")
    print("K4_CONTROL same rank at 5/2, bottom=-3/8")
    print("SHIFT_CONTROL C4 at 3/2: 1/16 fails, 1/8 strictly positive")


if __name__ == "__main__":
    gram()
    matroid()
    print("POSITIVE_KERNELS_OK")
