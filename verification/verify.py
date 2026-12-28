"""Finite regression tests; no claim to construct the infinite tower."""
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O")
V = range(4)  # F2^2; the common line is {0,1}
def sides(gap):
    for weights in product(range(1, 4), repeat=3):
        L = (0,) + weights
        if not all(L[x ^ y] <= L[x]+L[y] for x in V for y in V):
            continue
        for k in V:  # quotient by span(k); k = 0 is the identity
            if k and L[k] < gap:
                continue
            Q = tuple(min(L[x], L[x ^ k]) for x in V)
            if Q[1] in (0, L[1]):  # the induced common tower also has quotient lengths
                yield L, k, Q

def amalgamations():
    tests = mixed = 0
    for gap in (2, 3):
        for (B, b, U), (C, c, W) in product(sides(gap),repeat=2):
            if (B[1],U[1]) != (C[1],W[1]):
                continue
            tests += 1
            def pushed(L,R,x,y):
                return min(L[x]+R[y], L[x^1]+R[y^1])
            for x in V:
                for L,R in ((B,C),(U,W)):
                    assert pushed(L,R,x,0)==L[x] and pushed(L,R,0,x)==R[x]
            for x,y in product(V, repeat=2):
                low,high = pushed(B,C,x,y), pushed(U,W,x,y)
                assert high == min(pushed(B,C,x^e,y^f) for e in (0,b) for f in (0,c))
                if high==0 and low:
                    assert low >= gap
                    mixed += int(bool(U[x] and W[y]))
    assert mixed and tests
    print("Compatible amalgams:",tests,"mixed nonzero kernel representatives:",mixed)

def witnesses():
    for r in range(2,13):
        mask = (1<<r)-1
        for v in range(1<<r):
            q = min(v.bit_count(),(v^mask).bit_count())
            assert (q==0) == (v in (0,mask))
            if 2*v.bit_count()<r:
                assert q == v.bit_count()
        assert mask == sum(1<<i for i in range(r))
    print("Hamming witnesses: r=2..12, all vectors checked")
amalgamations()
witnesses()
