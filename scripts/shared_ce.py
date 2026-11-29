"""Exact counterexamples for the shared-sources variant (stage 4).

Independent faults, each source faulty with probability p; this law satisfies the
local-stochastic condition with w = p, and the cover weights quoted are those of the
obvious covers. All arithmetic is exact (fractions).
"""
from fractions import Fraction as Fr
from itertools import product

def prob(sources, event, p):
    tot = Fr(0)
    for bits in product([0, 1], repeat=len(sources)):
        F = {s for s, b in zip(sources, bits) if b}
        if event(F):
            k = sum(bits)
            tot += p**k * (1 - p)**(len(sources) - k)
    return tot

def ce1(p):
    """(Y) as stated in the task (partner-side covers anywhere in St) is too weak.
    Coordinates 1,2. Survivor old dirt at 1 = {a1}. Step sources s1 (coord 1), s2 (coord 2).
    Fresh dirt f_c = {s_c}. Partner side Y_1 = M_1 = {s2} (a step source of the OTHER
    coordinate: allowed by 'inside SB u St u SrcL(A1)'), Y_2 = empty. No junk, wmin = 2."""
    src = ['a1', 's1', 's2']
    DA = {1: lambda F: 'a1' in F, 2: lambda F: False}
    Y = {1: lambda F: 's2' in F, 2: lambda F: False}
    f = {1: lambda F: 's1' in F, 2: lambda F: 's2' in F}
    # no junk: J' = |{c : DA c or Y c}| >= 2
    Jp = lambda F: all(DA[c](F) or Y[c](F) for c in (1, 2))
    Dp = {c: (lambda c: lambda F: f[c](F) or (DA[c](F) and Y[c](F)))(c) for c in (1, 2)}
    exact = prob(src, lambda F: (not Jp(F)) and Dp[1](F) and Dp[2](F), p)
    # contract numbers: piA=piB=0, muA{1}=p, muA{2}=muA{12}=0, ql=0 (no last dirt),
    # muY{1}=p, muY{2}=muY{12}=0, qg=p.  inh'(A1) = inhOld'(A1) (ql = 0).
    muA = {(1,): p, (2,): 0, (1, 2): 0}
    muY = {(1,): p, (2,): 0, (1, 2): 0}
    inh = {(): 1}
    for A in [(1,), (2,), (1, 2)]:
        inh[A] = muA[A] * muY[A]
    bound = sum(p**(2 - len(A1)) * inh[A1] for A1 in [(), (1,), (2,), (1, 2)])
    return exact, bound

def ce2(p):
    """The delivered block of a check does NOT satisfy the shared-sources hypothesis if
    that check's partner-side step dirt M shares sources with its fresh dirt f (allowed in
    thm:filter) and the next check's partner side shares f's sources (allowed in the
    shared-sources paragraph). One coordinate c, wmin = 2 > n = 1 (no junk ever).
    Check 1: survivor dirt {a}, partner clean, step: f = {s, s'} (both needed), M = {s}.
    Delivered: D^old = DA and M = {a, s},  D^last = f = {s, s'}.
    Check 2: partner clean, M2 = {s} (shares the survivor's latest-step source s at the
    same coordinate), fresh dirt f2 = {s''}."""
    src = ['a', 's', 'sp', 'spp']
    Dold = lambda F: 'a' in F and 's' in F
    Dlast = lambda F: 's' in F and 'sp' in F
    DA = lambda F: Dold(F) or Dlast(F)
    Y = lambda F: 's' in F
    inh_exact = prob(src, lambda F: DA(F) and Y(F), p)
    dirt_exact = prob(src, lambda F: ('spp' in F) or (DA(F) and Y(F)), p)
    # numbers a reader would take: muOld{c} = muA*muY of check 1 = p*p, ql = p^2 (f needs
    # two faults), muY of check 2 = p, qg2 = p, no junk.
    inh_bound = p**2 * 1 + (p**2) * p          # ql * inhOld'(empty) + inhOld({c})
    dirt_bound = p + inh_bound                  # qg * 1 + inh'({c})
    return inh_exact, inh_bound, dirt_exact, dirt_bound

def ce2_fixed(p):
    """Same as ce2 but with check 1's partner-side step dirt on its own source m (not on a
    fresh-dirt source), as the corrected hypotheses require. Delivered old = {a, m},
    last = {s, s'}; check 2 shares s. The bounds now hold."""
    src = ['a', 'm', 's', 'sp', 'spp']
    Dold = lambda F: 'a' in F and 'm' in F
    Dlast = lambda F: 's' in F and 'sp' in F
    DA = lambda F: Dold(F) or Dlast(F)
    Y = lambda F: 's' in F
    inh_exact = prob(src, lambda F: DA(F) and Y(F), p)
    dirt_exact = prob(src, lambda F: ('spp' in F) or (DA(F) and Y(F)), p)
    inh_bound = p**2 * 1 + (p**2) * p
    dirt_bound = p + inh_bound
    return inh_exact, inh_bound, dirt_exact, dirt_bound

if __name__ == '__main__':
    for p in [Fr(1, 10), Fr(1, 100), Fr(1, 1000)]:
        e, b = ce1(p)
        print(f"CE1 p={p}: exact={e} ({float(e):.4e})  bound={b} ({float(b):.4e})  violated={e > b}")
    for p in [Fr(1, 10), Fr(1, 100), Fr(1, 1000)]:
        ie, ib, de, db = ce2(p)
        print(f"CE2 p={p}: inherited exact={float(ie):.4e} bound={float(ib):.4e} violated={ie > ib};"
              f"  dirt exact={float(de):.6e} bound={float(db):.6e} violated={de > db}")
    for p in [Fr(1, 10), Fr(1, 100), Fr(1, 1000)]:
        ie, ib, de, db = ce2_fixed(p)
        print(f"CE2-fixed p={p}: inherited exact={float(ie):.4e} bound={float(ib):.4e} ok={ie <= ib};"
              f"  dirt exact={float(de):.6e} bound={float(db):.6e} ok={de <= db}")
