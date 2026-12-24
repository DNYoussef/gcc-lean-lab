"""Exact checks for LocalRigidity.md. Run from the lab root, or pass its path."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path
import sys


def need(ok, message):
    if not ok:
        raise ValueError(message)


def difference(p, q):
    return [x-y for x, y in zip(p, q, strict=True)]


def dot(v, w):
    return sum(x*y for x, y in zip(v, w, strict=True))


def squared(p, q):
    d = difference(p, q)
    return dot(d, d)


def rank(rows):
    # Reduce exact rational rows against the pivot rows already found.
    basis = {}
    for row in rows:
        v = list(map(F, row))
        for i, x in enumerate(v):
            if not x:
                continue
            if i not in basis:
                basis[i] = [y/x for y in v[i:]]
                break
            for j, y in enumerate(basis[i], i):
                v[j] -= x*y
    return len(basis)


def matrix(points, edges):
    rows = []
    for i, j in edges:
        row = [0]*(3*len(points))
        for k, x in enumerate(difference(points[i], points[j])):
            row[3*i+k], row[3*j+k] = x, -x
        rows.append(row)
    return rows


def small():
    # The tetrahedron fixes the coordinate system. Add E off the triangle,
    # on the extension of AB, by joining E to B, C, D.
    a, b, c, d, e = (0,0,0), (3,0,0), (0,3,0), (0,0,3), (6,0,0)
    base = [a,b,c,d,e]
    edges = list(combinations(range(4), 2)) + [(1,4),(2,4),(3,4)]
    need(rank(matrix(base,edges)) == 9, 'rigid five-point base')
    p = (1,1,0)
    # Fix A and B distances. Then x=1 and y^2+z^2=1.
    # C can be reflected across the xz-plane to reverse the sign.
    pair = [a,b]
    samples = [(1,F(24,25),F(s*7,25)) for s in [-1,1]]
    need(len({squared(q,d) for q in samples})==2, 'different distances to D')
    for sign in [1,-1]:
        anchor = (0,sign*3,0)
        start = squared(p,anchor)
        need(start == 11-6*sign, 'initial distance')
        for q in samples:
            need([squared(q,k) for k in pair]==[2,5], 'retained bars')
            need(squared(q,anchor)-start == sign*F(6,25), 'two branches')
        for shift, count in [(0,1),(sign*F(6,25),2),(-sign*F(6,25),0)]:
            y = (11-start-F(shift))/(6*sign)
            z2 = 1-y*y
            need((2 if z2>0 else 1 if z2==0 else 0)==count, 'circle intersection')
    print('DELETION_OK both signs, 2/1/0 positions, wrong side excluded')

    # A unit vertical velocity spans each first-order nullspace.
    # Each acceleration row must give minus one.
    for third, possible in [(c,False),(e,True)]:
        rows = [difference(p,k) for k in [a,b,third]]
        need(rank(rows)==2 and all(row[2]==0 for row in rows), 'first order')
        need((rank([row+[-1] for row in rows])==2)==possible, 'second order')
    need(all(dot(difference(p,k),(0,-1,0))==-1 for k in (a,b,e)), 'rotation acceleration')
    need(all(squared(q,e)==squared(p,e) for q in samples), 'third collinear anchor')
    print('ATTACHMENT_OK equal rank 2, triangle blocks, line permits rotation')


def public_frame(root):
    # The two literal lists in Struts.lean. Treat them as data, never code.
    text = (root/'parts/crossmath/CrossMath/Struts.lean').read_text('utf-8')
    frame = text.split('\ndef frame (x : ')[1].split(':=',1)[1].split('\n\n')[0].replace('!', '')
    bars = text.split('\ndef bars : Bars 12 30 :=')[1].split('\n\n')[0].replace('!', '')
    edges = json.loads(bars.replace('(', '[').replace(')', ']'))
    p, other = [json.loads(frame.replace('(x+1)',t)) for t in ('1','2')]
    need(len(p)==len(other)==12 and len(edges)==30, 'public lists')
    need(rank([difference(q,p[0]) for q in p[1:]])==3, 'spatial span')
    rows = matrix(p, edges)
    need(rank(rows)==29 and rank(matrix(other,edges))==30, 'exceptional point')
    v = [difference(q,r) for q,r in zip(other,p,strict=True)]
    velocity = [x for q in v for x in q]
    need(all(dot(row,velocity)==0 for row in rows), 'flex')
    need(dot(difference(p[0],p[1]),difference(v[0],v[1]))==4, 'non-rigid velocity')
    w = [2]*24 + [-3]*6
    need(all(dot(w,col)==0 for col in zip(*rows)), 'equilibrium')
    speed = [squared(v[i],v[j]) for i,j in edges]
    need(speed==[2]*24+[0]*6 and dot(w,speed)==96, 'stress work')

    def augmented(missing, target):
        # A times acceleration plus squared relative speeds must give
        # zero on retained bars and the requested coefficient on the gap.
        return [row+[(target if k==missing else 0)-speed[k]] for k,row in enumerate(rows)]

    need(rank(augmented(-1,0))==30, 'all bars should block acceleration')
    counts = Counter()
    for j, weight in enumerate(w):
        need(rank(rows[:j]+rows[j+1:])==29, 'dependent after deletion')
        coefficient = F(96,weight)
        need(rank(augmented(j,coefficient))==29, 'correct coefficient refused')
        need(rank(augmented(j,-coefficient))==30, 'wrong sign accepted')
        counts[coefficient]+=1
    need(counts=={48:24,-32:6}, 'coefficient counts')
    print('FRAME_OK 30 deletions rank 29, 24 at +48, 6 at -32, 30 reversed signs rejected')


if __name__ == '__main__':
    need(len(sys.argv)<=2, 'usage: python check.py [lab_root]')
    small()
    public_frame(Path(sys.argv[1]) if len(sys.argv)==2 else Path.cwd())
    print('LOCAL_RIGIDITY_OK')
