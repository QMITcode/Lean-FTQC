"""Exact probability of the final event of the stage-10A non-vacuity instance (NonVacuityR.lean)
for independent faults of probability p on each of the 7 sources, by brute force over the
2^7 fault patterns, with the events built exactly as in the Lean definitions
(evData / Jout / inhD / deliv / prefixEv, K = 1, w_min = 1, one column, sector false)."""
from fractions import Fraction as Fr
from itertools import product

LOC = {0: {0}, 1: {0, 1}, 2: {2}, 3: {1, 2, 3, 4}, 4: {1, 3, 5}, 5: {6}}


def bad(e, F):            # t1 = 0, no inner ancillas: some location of the cone is faulty
    return bool(LOC[e] & F)


def final(F):
    JA = bad(0, F)                    # survivor leaf junk (leafJE = {e0})
    DA = bad(1, F)                    # survivor dirt at column 0: old = none, last = e1
    JB = False                        # partner leaf: no junk events
    DB = bad(2, F)                    # partner dirt at column 0: last = e2
    M = bad(3, F)                     # partner-side step dirt (measurement e3)
    f = bad(4, F)                     # fresh dirt (correction e4)
    R0 = bad(3, F)                    # rejection of attempt 0 = measurement event bad
    Y = DB or M
    Jout = (JA and JB) or ((not JA) and (not JB) and (DA or Y))     # w_min = 1, one column
    inh = (JA and not JB and Y) or ((not JA) and JB and DA) or ((not JA) and (not JB) and DA and Y)
    junk = ((not R0) and Jout) or R0  # deliv R Jout 1  ∪  prefixEv R 1
    D2 = (not R0) and (inh or f)      # delivered old ∪ delivered last, sector false, column 0
    exc = bad(5, F) or D2             # outer event: inner event e5 bad or column dirty (t2 = 0)
    return junk or exc


def exact(p):
    tot = Fr(0)
    for bits in product([0, 1], repeat=7):
        F = {i for i, b in enumerate(bits) if b}
        if final(F):
            k = len(F)
            tot += p ** k * (1 - p) ** (7 - k)
    return tot


def U(p):
    return 7 * p / (1 - 8 * p) + 8 * p + p + (5 * p + 5 * p ** 2) / (1 - 8 * p)


for p in (Fr(1, 10), Fr(1, 100), Fr(1, 1000)):
    ex, u = exact(p), U(p)
    closed = 1 - (1 - p) ** 6
    print(f"NVR p={p}: exact={ex} ({float(ex):.6e})  1-(1-p)^6={closed == ex}  "
          f"U={u} ({float(u):.6e})  ok={ex <= u}")
