"""Only the two helpers needed by assessment.py, with a local game import."""
import game as g


def require(ok, why):
    if not ok:
        raise ValueError(why)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))
