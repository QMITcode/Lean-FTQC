#!/usr/bin/env python3
"""The bound U of Main.two_level_closure on the skeleton of the BootLoops example
closure-two-level-steane.json, in exact rationals.

Every moment function here depends only on the number of coordinates, so the sums over
subsets in the Lean definitions (numsN, numsTG, coneW, progW) are binomial sums.  The
skeleton (location counts L and ancillas in each cone, events of the raw preparations and of
the steps of checks, outer events) is the output of skel.py on BootLoops ftqc_integration
at 3e81a3f.  Differences from the number BootLoops prints are listed by main().

Usage: steane_inst.py [--K 4] [--json out.json]
"""
import argparse
import json
import sys
from fractions import Fraction as Fr
from math import comb

sys.set_int_max_str_digits(0)
N = 7           # coordinates of the inner code and columns of the outer code
T1 = T2 = 1
P = Fr(1, 10 ** 6)
BL_UPPER = Fr(512037571411369584327634297902626407959914543315879, 10 ** 63)


def prime(m):
    return lambda k: Fr(1) if k == 0 else m(k)


def conv(f, g):
    """k -> sum_j C(k, j) f(j) g(k - j): the sum over splittings of a set of size k."""
    return lambda k: sum(comb(k, j) * f(j) * g(k - j) for j in range(k + 1))


def table(f, kmax=N):
    vals = [f(k) for k in range(kmax + 1)]
    return lambda k: vals[k]


# ---- inner trees: Stage3.numsN (TreeNode.lean, TreeFail.nodeNumsF) -------------------------

def node_inner(x, K, wmin, qm, qg, rho_step, a, b):
    """a, b: (pi, mu) with pi[s] a number and mu[s] a function of k >= 1; s in "XZ"."""
    pA, pB, mA, mB = a[0][x], b[0][x], a[1][x], b[1][x]
    rho = pA + pB + N * mA(1) + N * mB(1) + rho_step
    assert 0 <= rho < 1
    yn = conv(prime(mB), lambda k: qm ** k)                       # muYn muB qm
    junk = pA * pB + comb(N, wmin) * conv(prime(mA), yn)(wmin)    # junkN
    inh = lambda k: mA(k) * yn(k) + pB * mA(k) + pA * yn(k)       # inhN
    dirt = conv(lambda k: qg[x] ** k, prime(inh))                 # dirtN
    pi, mu = {}, {}
    for s in "XZ":
        if s == x:
            pi[s] = junk / (1 - rho) + rho ** K
            mu[s] = table(lambda k, d=dirt: d(k) / (1 - rho))
        else:
            pi[s] = (a[0][s] + b[0][s]) / (1 - rho) + rho ** K
            other = conv(prime(a[1][s]), conv(prime(b[1][s]), lambda k, s=s: qg[s] ** k))   # dirtON
            mu[s] = table(lambda k, o=other: o(k) / (1 - rho))
    return (pi, mu), rho


def inner_tree(seq, wmin, leaf, K):
    lf = ({s: leaf[s]["junk"] * P for s in "XZ"},
          {s: (lambda k, s=s: (leaf[s]["local"] * P) ** k) for s in "XZ"})
    cur, rhos = lf, []
    for x in seq:                                                 # balanced: both children equal
        cur, rho = node_inner(x, K, wmin[x], 2 * P, dict(X=2 * P, Z=2 * P), 2 * N * P, cur, cur)
        rhos.append(rho)
    return cur, rhos


# ---- cones: Closure.coneW, Columns.progW --------------------------------------------------

def union_moment(procs):
    """multiMu: k -> moment of the union of the processes (each primed)."""
    m = lambda k: Fr(1) if k == 0 else Fr(0)
    for f in reversed(procs):
        m = table(conv(prime(f), m))
    return m


def cone_w(L, atoms, anc):
    """v(e) = sum of the junk weights of the ancillas in the cone + C(N, t1+1) * union moment."""
    procs = [lambda k: (L * P) ** k]
    junk = Fr(0)
    for (kind, s), mult in atoms.items():
        for _ in range(mult):
            procs.append(anc[kind][1][s])
            junk += anc[kind][0][s]
    return junk + comb(N, T1 + 1) * union_moment(procs)(T1 + 1)


# ---- outer trees: Shared.numsTG (SharedTwoG.lean) -----------------------------------------

def whole(m2):
    """wholeMu: k -> sum_j C(k, j) prime2 mu (j, k - j)."""
    return table(lambda k: sum(comb(k, j) * (Fr(1) if k == 0 else m2(j, k - j)) for j in range(k + 1)))


def node_outer(x, K, wmin, gm, gf, rho_step, a, b):
    """a, b: (pi, mu) with mu[s] a function of (old, last) sizes; gm, gf[s] rates (powRate)."""
    pA, pB, mA, mB = a[0][x], b[0][x], a[1][x], b[1][x]
    WA, WB = whole(mA), whole(mB)
    rho = pA + pB + N * WA(1) + N * WB(1) + rho_step
    assert 0 <= rho < 1
    ys = table(conv(prime(WB), prime(lambda k: gm ** k)))         # muYsG
    junk = pA * pB + comb(N, wmin) * conv(WA, prime(ys))(wmin)    # junkG
    zb = lambda k: Fr(1) if k == 0 else ys(k) + pB                # zbG
    inh = table(lambda k: sum(comb(k, j) * mA(j, k - j) * zb(j) for j in range(k + 1)) + pA * ys(k))
    pi, mu = {}, {}
    for s in "XZ":
        g = prime(lambda k, s=s: gf[s] ** k)
        if s == x:
            pi[s] = junk / (1 - rho) + rho ** K
            mu[s] = lambda k, l, g=g: prime(inh)(k) * g(l) / (1 - rho)          # jointG
        else:
            pi[s] = (a[0][s] + b[0][s]) / (1 - rho) + rho ** K
            o = table(conv(whole(a[1][s]), prime(whole(b[1][s]))))
            mu[s] = lambda k, l, o=o, g=g: o(k) * g(l) / (1 - rho)              # otherMuG
    return (pi, mu), rho


X, Z = "X", "Z"
E = lambda L, **at: (L, {(k[:-1], k[-1]): v for k, v in at.items()})
LAST = {X: E(5, plusX=2, zeroX=1), Z: E(5, zeroZ=2, plusZ=1)}     # the last two layers, every block
RAW = {     # events before the last two layers, per block 0..6: (sector, event)
    "zero2": [(X, E(6, plusX=2))] * 3 + [(X, E(10, plusX=3, zeroX=1)), (X, E(12, plusX=4, zeroX=1)),
              (X, E(9, plusX=3, zeroX=1)), (X, E(11, plusX=3, zeroX=1))] +
             [(Z, E(13, plusZ=2, zeroZ=4))] * 3 + [(Z, E(7, zeroZ=2, plusZ=1))] * 4,
    "plus2": [(X, E(12, zeroX=1, plusX=4))] * 3 + [(X, E(6, plusX=2))] * 4 +
             [(Z, E(7, zeroZ=2, plusZ=1))] * 3 + [(Z, E(11, zeroZ=3, plusZ=2)), (Z, E(13, zeroZ=4, plusZ=2)),
              (Z, E(10, zeroZ=3, plusZ=2)), (Z, E(12, zeroZ=3, plusZ=2))],
}
STEP = {    # check of sector s: partner's measurement, survivor's two corrections
    X: dict(meas=E(8, plusX=2, zeroX=2), fresh={X: E(6, plusX=2, zeroX=1), Z: E(8, zeroZ=3, plusZ=1)}),
    Z: dict(meas=E(6, zeroZ=2), fresh={X: E(9, plusX=3, zeroX=2), Z: E(6, zeroZ=2, plusZ=1)}),
}
PROGRAM = [E(6, plusX=2, zeroX=1), E(6, zeroZ=2, plusZ=1), E(8, plusX=2, zeroX=2), E(9, zeroZ=3),
           E(10, plusX=3, zeroX=2), E(9, zeroZ=3, plusZ=1), E(3, plusX=1, zeroX=1), E(2, zeroZ=1)]
OUTER = [(X, [0, 2], ["zero2", "plus2"]), (Z, [1, 3], ["zero2", "plus2", "zero2"]),
         (X, [2, 4, 6], ["plus2", "zero2"]), (Z, [3, 5, 7], ["zero2"])]
DELIVERED = ["zero2", "plus2", "zero2"]
INNER = dict(zero=dict(seq="XZ", wmin=dict(X=4, Z=3), leaf=dict(X=dict(junk=6, local=2), Z=dict(junk=5, local=3))),
             plus=dict(seq="ZX", wmin=dict(X=3, Z=4), leaf=dict(X=dict(junk=5, local=3), Z=dict(junk=6, local=2))))
OUTER_TREE = dict(zero2=dict(seq="XZ", wmin=dict(X=4, Z=3)), plus2=dict(seq="ZX", wmin=dict(X=3, Z=4)))


def compute(K1, K2):
    anc, rep = {}, {}
    for kind, d in INNER.items():
        anc[kind], rhos = inner_tree(d["seq"], d["wmin"], d["leaf"], K1)
        rep[kind] = dict(pi={s: anc[kind][0][s] for s in "XZ"}, mu1={s: anc[kind][1][s](1) for s in "XZ"}, rho=rhos)
    v = lambda e: cone_w(e[0], e[1], anc)
    steps = {}
    for s, d in STEP.items():
        meas, fr = v(d["meas"]), {t: v(d["fresh"][t]) for t in "XZ"}
        steps[s] = dict(gm=meas, gf=fr, rho_step=N * (meas + fr[X] + fr[Z]))
    out = {}
    for kind, d in OUTER_TREE.items():
        pi = {s: sum(v(e) for t, e in RAW[kind] if t == s) for s in "XZ"}
        last = {s: v(LAST[s]) for s in "XZ"}
        cur = (pi, {s: (lambda k, l, s=s: (Fr(1) if l == 0 else last[s] ** l) if k == 0 else Fr(0)) for s in "XZ"})
        rhos = []
        for x in d["seq"]:
            st = steps[x]
            cur, rho = node_outer(x, K2, d["wmin"][x], st["gm"], st["gf"], st["rho_step"], cur, cur)
            rhos.append(rho)
        out[kind] = (cur[0], {s: whole(cur[1][s]) for s in "XZ"})
        rep[kind] = dict(pi=cur[0], mu1={s: out[kind][1][s](1) for s in "XZ"}, rho=rhos, leaf_pi=pi, leaf_last=last)
    vs = [v(e) for e in PROGRAM]
    U = {s: sum(out[k][0][s] for k in DELIVERED) for s in "XZ"}
    events = []
    for s, evs, ancs in OUTER:
        beta = sum(vs[i] for i in evs)
        w = comb(N, T2 + 1) * union_moment([lambda k: beta ** k] + [out[k][1][s] for k in ancs])(T2 + 1)
        events.append(w)
        U[s] += w
    return dict(U=U[X] + U[Z], U_sector=U, events=events, v=vs, steps=steps, rep=rep)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--K", type=int, nargs=2, default=[4, 3], help="attempts in the inner and outer trees")
    ap.add_argument("--json", default=None)
    a = ap.parse_args()
    r = compute(*a.K)
    U = r["U"]
    print(f"K = {a.K}")
    for kind, d in r["rep"].items():
        print(f"  {kind:6s} pi X {float(d['pi'][X]):.4e} Z {float(d['pi'][Z]):.4e}   mu(1) X {float(d['mu1'][X]):.5e} "
              f"Z {float(d['mu1'][Z]):.5e}   rho {[f'{float(x):.3e}' for x in d['rho']]}")
    print("  v(e), program:", [f"{float(x):.4e}" for x in r["v"]])
    print("  outer events:", [f"{float(x):.4e}" for x in r["events"]])
    print(f"  U(X) = {float(r['U_sector'][X]):.6e}   U(Z) = {float(r['U_sector'][Z]):.6e}")
    print(f"  U    = {float(U):.6e}   BootLoops upper = {float(BL_UPPER):.6e}   ratio = {float(U / BL_UPPER):.4f}")
    if a.json:
        json.dump(dict(K=a.K, U=str(U), U_float=float(U), U_sector={s: str(x) for s, x in r["U_sector"].items()},
                       bootloops_upper=str(BL_UPPER), ratio=float(U / BL_UPPER)), open(a.json, "w"), indent=1)


if __name__ == "__main__":
    main()
