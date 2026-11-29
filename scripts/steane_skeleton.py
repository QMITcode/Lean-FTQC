import json, sys
from fractions import Fraction
from ftqc_gadgets import cones
from ftqc_compose import tails, filters as fl, filters_ls as ls, closure
spec = json.load(open("ftqc_compose/examples/closure-two-level-steane.json"))
def dump(program, two, contracts=None, label=""):
    prog = cones.Program.from_json(program)
    flow = cones.Flow(prog, two=two)
    print("==", label, "events", len(flow.events), "sources", len(flow.sources), "two", flow.two)
    for i, ev in enumerate(flow.events):
        if ev["node"] is None:
            print(i, {k: ev[k] for k in ev if k != "node"}); continue
        L, atoms = flow.weight(flow.cone(ev))
        print(i, {k: ev.get(k) for k in ("tag","kind","sector","block","tick")}, "L", L, "atoms", dict(atoms))
    if flow.two:
        ev_of = {i: s["event"] for i, s in enumerate(flow.sources) if s["level"] == 2 and s["kind"] == "event"}
        for o in flow.outer:
            mem = []
            for i in cones._bits(flow.cone_of[o["node"]]):
                s = flow.sources[i]
                mem.append(("ev", ev_of[i]) if i in ev_of else (s["kind"], s.get("what"), s.get("sector")))
            print("OUTER", {k: o[k] for k in o if k != "node"}, mem)
        print("TERMS", [t["tag"] for t in flow.terms])
    return flow
dump(spec["program"], True, label="program")
dump(spec["outer_ancillas"]["zero2"]["raw"]["program"], None, label="raw zero2")
dump(spec["outer_ancillas"]["plus2"]["raw"]["program"], None, label="raw plus2")
for s in "XZ":
    print("STEP", s, json.dumps(fl._step_program(s)))
    dump(fl._step_program(s), None, label="step "+s)
print("uniform XZ", fl.uniform("XZ")); print("uniform ZX", fl.uniform("ZX"))
print("shared", fl.shared_sources("XZ"), fl.shared_sources("ZX"))
r = closure.closure_result(spec)
print("UPPER", r["upper"])
print(json.dumps(r["by_tag"]))
