#!/usr/bin/env python3
"""Stage 7, R3: exact probability of the final event of the NonVacuity7 instance, by brute
force over all 2^10 fault patterns with independent faults of probability p on every
physical source, compared with the Lean bound U (evaluated in NonVacuity7.lean as
U = 6p/(1-4p) + (4p)^2 + 2p). The events below transcribe the Lean definitions
(blkT/nodeEvT/evKT of SharedTwo.lean, Jout/inhD of FilterCalculus.lean, deliv/prefixEv,
coneBad with t1 = 0 and one inner coordinate, anyEv).

Sources 0..9: attempt k in {0,1} uses 4k+0 (survivor copy's latest-step location, SHARED
with the partner's measurement), 4k+1 (measurement's own location, in St0), 4k+2 (survivor's
fresh correction, in Src), 4k+3 (partner copy's old dirt); 8 = program location; 9 = inner
ancilla region.
"""
from fractions import Fraction
from itertools import product

LOC = {  # inner events: locations (one inner coordinate)
    'A0': {0}, 'M0': {0, 1}, 'f0': {2}, 'B0': {3},
    'A1': {4}, 'M1': {4, 5}, 'f1': {6}, 'B1': {7},
    'P': {8},
}


def bad(e, F):
    """coneBad with t1 = 0: a location faulty, or (event P) the consumed inner ancilla dirty
    (its dirt event is 'source 9 faulty'; its junk event is empty)."""
    if LOC[e] & F:
        return True
    return e == 'P' and 9 in F


def final(F):
    R = [bad('M0', F), bad('M1', F)]          # rejection = measurement event bad
    def attempt(k):
        JA = JB = False                        # leaf junk events are empty
        DA = bad('A%d' % k, F)                 # survivor: old dirt empty, last dirt = A_k
        DB = bad('B%d' % k, F)                 # partner: old dirt = B_k, last dirt empty
        M = bad('M%d' % k, F)
        f = bad('f%d' % k, F)
        Y = DB or M
        Jout = (JA and JB) or ((not JA) and (not JB) and (DA or Y))   # w_min = 1, one column
        inh = (JA and not JB and Y) or ((not JA) and JB and DA) or \
              ((not JA) and (not JB) and DA and Y)
        return Jout, inh, f
    def deliv(i):
        for k in range(2):
            if all(R[j] for j in range(k)) and not R[k] and attempt(k)[i]:
                return True
        return False
    J2 = deliv(0) or (R[0] and R[1])           # deliv Jout  ∪  prefixEv R 2
    D2 = deliv(1) or deliv(2)                  # delivered old (inherited) ∪ last (fresh)
    Exc = bad('P', F) or D2                    # column 0 dirty (t2 = 0)
    return J2 or Exc


def exact(p):
    tot = Fraction(0)
    for bits in product([0, 1], repeat=10):
        F = {i for i in range(10) if bits[i]}
        if final(F):
            pr = Fraction(1)
            for b in bits:
                pr *= p if b else (1 - p)
            tot += pr
    return tot


def U(p):
    rho = 4 * p
    return 6 * p / (1 - rho) + rho ** 2 + 2 * p


for p in [Fraction(1, 10), Fraction(1, 100), Fraction(1, 1000)]:
    ex, u = exact(p), U(p)
    print(f"NV7 p={p}: exact={ex} ({float(ex):.6e})  U={u} ({float(u):.6e})  ok={ex <= u}")
