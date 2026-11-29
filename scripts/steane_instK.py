#!/usr/bin/env python3
"""Stage 11N: the bound U of the two-level Steane example with the event shapes of the
CIRCUIT MODEL (retries inflate the static cones), in exact rationals.

The computation is that of steane_inst.py (imported, unchanged), with the event tables built
from the inflation rule instead of BootLoops' single-copy counts:

* a block delivered by an outer purification NODE with K attempts carries, in the static cone of
  every later inner event that reads it, the latest-correction sources of ALL K attempts of that
  node's check (which attempt is delivered depends on the faults).  One attempt's latest-step
  cone (FactoryOuterPack.step_last) is, per coordinate:
      X: 3 locations, 1 |+> reading, 1 |0> reading;   Z: 2 locations, 0 |+>, 1 |0>,
  so a node-delivered block contributes K times that; a LEAF-delivered block (raw preparation,
  one execution) contributes it once.  BootLoops counts one copy everywhere ("std" sources).
* step events of a check of sector x (FactoryOuterPack.step_cones): own locations and own
  readings, plus the latest-step cones of the inputs listed in the cone's k2 part
  (role 0 = survivor, 1 = partner).
* program events (CIRCUIT_NOTES 5, steane_circuit_dump.json): the non-std part of the cone plus
  one latest-step cone per std block in it; every std block of the program (Q, ~p, ~z) is
  delivered by the ROOT of an outer tree (K2 attempts).

With inflate=False and rho_mode="all" the tables are exactly those of steane_inst.py and the
result is checked against steane_inst.json (sanity check).

Usage: python3 -I steane_instK.py [--K1 4] [--K2 3] [--rho meas|all] [--json steane_instK.json]
"""
import argparse
import json
import os
import sys
from fractions import Fraction as Fr
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import steane_inst as SI  # noqa: E402  (the stage-8 computation, unchanged)

sys.set_int_max_str_digits(0)
N, P, X, Z = SI.N, SI.P, SI.X, SI.Z
E = SI.E

# ---- the tables ------------------------------------------------------------------------------

#: one attempt's latest-correction cone of a delivered block, per sector: (L, #|+>, #|0>)
LATEST1 = {X: (3, 1, 1), Z: (2, 0, 1)}

#: step_cones of FactoryOuterPack: check sector x -> event -> (own L, own |+>, own |0>, k2 list)
#: event "meas" = partner measurement (op 3, sector x), "fX"/"fZ" = survivor ECa/ECb (ops 4, 5)
STEP_CONES = {
    X: dict(meas=(2, 0, 0, [(1, X), (0, X)]), fX=(3, 1, 0, [(0, X)]), fZ=(4, 1, 1, [(0, Z), (1, Z)])),
    Z: dict(meas=(2, 0, 0, [(1, Z), (0, Z)]), fX=(3, 1, 0, [(0, X), (1, X)]), fZ=(4, 1, 1, [(0, Z)])),
}

#: program events (CIRCUIT_NOTES 5): sector, non-std part (L, |+>, |0>), number of std blocks
PROGRAM_BASE = [(X, (3, 1, 0), 1), (Z, (4, 1, 1), 1), (X, (5, 1, 1), 1), (Z, (5, 0, 1), 2),
                (X, (7, 2, 1), 1), (Z, (7, 1, 2), 1), (X, (3, 1, 1), 0), (Z, (2, 0, 1), 0)]


def add(a, b, m=1):
    return tuple(x + m * y for x, y in zip(a, b))


def step_shapes(x, m_in):
    """shapes of the three step events of a check of sector x whose inputs' latest-step cones
    have m_in copies (1 for leaf inputs, K of the input node otherwise)"""
    out = {}
    for ev, (L, np_, nz, k2) in STEP_CONES[x].items():
        sh = (L, np_, nz)
        for _role, s in k2:
            sh = add(sh, LATEST1[s], m_in)
        out[ev] = sh
    return out


def program_shapes(m_std):
    return [(s, add(base, LATEST1[s], n * m_std)) for s, base, n in PROGRAM_BASE]


def shape_to_E(s, sh):
    L, np_, nz = sh
    at = {}
    if np_:
        at["plus" + s] = np_
    if nz:
        at["zero" + s] = nz
    return E(L, **at)


def check_program_against_dump():
    """the non-std parts and std counts of PROGRAM_BASE against steane_circuit_dump.json"""
    path = os.path.join(HERE, "steane_circuit_dump.json")
    if not os.path.exists(path):
        return None
    d = json.load(open(path))
    ok = True
    for (s, base, n), ev in zip(PROGRAM_BASE, d["program"]["events"]):
        cs = ev["cone_short"]
        std_cls = sum(1 for c in cs if "std" in c and c.startswith("cls"))
        std_p = sum(1 for c in cs if "std" in c and c.startswith("atom[plus"))
        std_z = sum(1 for c in cs if "std" in c and c.startswith("atom[zero"))
        L, a = ev["L"], ev["atoms"]
        npl, nzr = a.get("plus" + s, 0), a.get("zero" + s, 0)
        ok &= ev["sector"] == s
        ok &= (std_cls, std_p, std_z) == tuple(n * y for y in LATEST1[s])
        ok &= (L - std_cls, npl - std_p, nzr - std_z) == base
    return ok


# ---- the computation (steane_inst.compute with per-node outer parameters) --------------------

def compute(K1=4, K2=3, inflate=True, rho_mode="meas"):
    anc, rep = {}, {}
    for kind, d in SI.INNER.items():
        anc[kind], rhos = SI.inner_tree(d["seq"], d["wmin"], d["leaf"], K1)
        rep[kind] = dict(pi={s: anc[kind][0][s] for s in "XZ"}, mu1={s: anc[kind][1][s](1) for s in "XZ"}, rho=rhos)
    v = lambda e: SI.cone_w(e[0], e[1], anc)
    vsh = lambda s, sh: v(shape_to_E(s, sh))

    def params(x, m_in):
        sh = step_shapes(x, m_in)
        meas, fr = vsh(x, sh["meas"]), {X: vsh(X, sh["fX"]), Z: vsh(Z, sh["fZ"])}
        rs = N * meas if rho_mode == "meas" else N * (meas + fr[X] + fr[Z])
        return dict(gm=meas, gf=fr, rho_step=rs, shapes=sh)

    m_root = K2 if inflate else 1
    steps = {"lower": {x: params(x, 1) for x in "XZ"}, "root": {x: params(x, m_root) for x in "XZ"}}
    out = {}
    for kind, d in SI.OUTER_TREE.items():
        pi = {s: sum(v(e) for t, e in SI.RAW[kind] if t == s) for s in "XZ"}
        last = {s: v(SI.LAST[s]) for s in "XZ"}
        cur = (pi, {s: (lambda k, l, s=s: (Fr(1) if l == 0 else last[s] ** l) if k == 0 else Fr(0)) for s in "XZ"})
        rhos = []
        for lvl, x in zip(["lower", "root"], d["seq"]):
            st = steps[lvl][x]
            cur, rho = SI.node_outer(x, K2, d["wmin"][x], st["gm"], st["gf"], st["rho_step"], cur, cur)
            rhos.append(rho)
        out[kind] = (cur[0], {s: SI.whole(cur[1][s]) for s in "XZ"})
        rep[kind] = dict(pi=cur[0], mu1={s: out[kind][1][s](1) for s in "XZ"}, rho=rhos, leaf_pi=pi, leaf_last=last)
    prog = program_shapes(K2 if inflate else 1)
    vs = [vsh(s, sh) for s, sh in prog]
    U = {s: sum(out[k][0][s] for k in SI.DELIVERED) for s in "XZ"}
    junk = dict(U)
    events = []
    for s, evs, ancs in SI.OUTER:
        beta = sum(vs[i] for i in evs)
        w = comb(N, SI.T2 + 1) * SI.union_moment([lambda k: beta ** k] + [out[k][1][s] for k in ancs])(SI.T2 + 1)
        events.append(w)
        U[s] += w
    return dict(U=U[X] + U[Z], U_sector=U, junk=junk, events=events, v=vs, prog=prog, steps=steps, rep=rep)


def fmt(x, d=4):
    return f"{float(x):.{d}e}"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--K1", type=int, default=4)
    ap.add_argument("--K2", type=int, default=3)
    ap.add_argument("--rho", choices=["meas", "all"], default="meas")
    ap.add_argument("--json", default=os.path.join(HERE, "steane_instK.json"))
    a = ap.parse_args()

    # sanity: inflation off, stage-8 rho_step -> exactly the stage-8 number
    old = compute(a.K1, a.K2, inflate=False, rho_mode="all")
    ref = json.load(open(os.path.join(HERE, "steane_inst.json")))
    assert str(old["U"]) == ref["U"], "sanity check against steane_inst.json FAILED"
    assert old["U"] == SI.compute(a.K1, a.K2)["U"]
    print("sanity: inflate=False, rho=all reproduces steane_inst.json exactly:", fmt(old["U"], 9))
    print("program events against steane_circuit_dump.json:", check_program_against_dump())
    old_m = compute(a.K1, a.K2, inflate=False, rho_mode="meas")
    print("  (inflate=False, rho=meas:", fmt(old_m["U"], 9), ")")
    inf_rho_all = compute(a.K1, a.K2, inflate=True, rho_mode="all")

    r = compute(a.K1, a.K2, inflate=True, rho_mode=a.rho)
    U = r["U"]
    print(f"\nK1 = {a.K1}, K2 = {a.K2}, rho_step = {'7 v(meas)' if a.rho == 'meas' else '7 (v(meas)+v(fX)+v(fZ))'}")
    for lvl in ["lower", "root"]:
        for x in "XZ":
            st = r["steps"][lvl][x]
            print(f"  {lvl:5s} check {x}: shapes {st['shapes']}  gm {fmt(st['gm'])} gfX {fmt(st['gf'][X])} "
                  f"gfZ {fmt(st['gf'][Z])} rho_step {fmt(st['rho_step'])}")
    for kind, d in r["rep"].items():
        print(f"  {kind:6s} pi X {fmt(d['pi'][X])} Z {fmt(d['pi'][Z])}  mu(1) X {fmt(d['mu1'][X])} "
              f"Z {fmt(d['mu1'][Z])}  rho {[fmt(x, 3) for x in d['rho']]}")
    print("  program shapes:", r["prog"])
    print("  v(e), program:", [fmt(x) for x in r["v"]], " (old:", [fmt(x) for x in old["v"]], ")")
    print("  outer events:", [fmt(x) for x in r["events"]], " (old:", [fmt(x) for x in old["events"]], ")")
    print("  delivered junk: X", fmt(r["junk"][X]), "Z", fmt(r["junk"][Z]),
          " (old: X", fmt(old["junk"][X]), "Z", fmt(old["junk"][Z]), ")")
    print(f"  U(X) = {fmt(r['U_sector'][X], 6)}   U(Z) = {fmt(r['U_sector'][Z], 6)}")
    print(f"  U    = {fmt(U, 9)}   (old formal {fmt(old['U'], 9)}, BootLoops {fmt(SI.BL_UPPER, 6)}, "
          f"ratio new/old {float(U / old['U']):.4f})")
    print(f"  with rho_step = 7 (meas + fX + fZ): U = {fmt(inf_rho_all['U'], 9)}")
    print(f"  U digits: numerator {len(str(U.numerator))}, denominator {len(str(U.denominator))}")
    print(f"U = {U.numerator}/{U.denominator}" if os.environ.get("PRINT_FRACTION") else
          "  (set PRINT_FRACTION=1 to print the fraction; it is in the JSON)")
    if a.json:
        json.dump(dict(K1=a.K1, K2=a.K2, rho=a.rho, U=str(U), U_float=float(U),
                       U_sector={s: str(x) for s, x in r["U_sector"].items()},
                       U_old=str(old["U"]), U_old_float=float(old["U"]),
                       program_shapes=r["prog"],
                       step_shapes={lvl: {x: r["steps"][lvl][x]["shapes"] for x in "XZ"} for lvl in r["steps"]},
                       v=[str(x) for x in r["v"]], events=[str(x) for x in r["events"]],
                       junk={s: str(x) for s, x in r["junk"].items()},
                       intermediates={
                           "zero2_piZ": str(r["rep"]["zero2"]["pi"][Z]),
                           "plus2_mu1X": str(r["rep"]["plus2"]["mu1"][X]),
                           "root_gmZ": str(r["steps"]["root"][Z]["gm"]),
                           "event1": str(r["events"][1]),
                           "U_X": str(r["U_sector"][X])},
                       bootloops_upper=str(SI.BL_UPPER)), open(a.json, "w"), indent=1)
        print("wrote", a.json)


if __name__ == "__main__":
    main()
