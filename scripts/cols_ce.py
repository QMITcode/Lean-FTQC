"""Stage 6: exact checks (independent faults of probability p on every source, which is a
local-stochastic law with weights p).

CE-old: the outer ancilla's OLD region may NOT be placed inside a program column set Col(c).
  Two columns, outer radius t2 = 1 (failure = both columns dirty).
  Program: one inner event at column 0, bad iff source s is faulty, v = p, Col(0) = {s};
  no program event at column 1.
  Consumed outer ancilla: region {s} (inside Col(0)), no junk, dirty at column 1 iff s faulty.
  Its contract: pi = 0, mu({1}) = p, mu({0}) = 0, mu({0,1}) = 0 (valid on region {s}).
  Union-moment bound (G1 formula): sum over A' in {0,1}.powerset of
     prime(colMu)(A') * prime(mu)({0,1} minus A') = 0 + p*p + 0 + 0 = p^2.
  Exact: Pr[both columns dirty] = Pr[s] = p > p^2.

NV6: the instance of NonVacuity6.lean. Sources 0..3. Column 0 dirty iff 0 or 3 faulty,
  column 1 dirty iff 1 or 2 faulty. Final = both dirty. Lean bound U = 8 p^2.
"""
from fractions import Fraction as Fr
from itertools import product

def pr(event, n, p):
    tot = Fr(0)
    for bits in product([0, 1], repeat=n):
        F = {i for i, b in enumerate(bits) if b}
        if event(F):
            q = Fr(1)
            for b in bits:
                q *= p if b else 1 - p
            tot += q
    return tot

for p in [Fr(1, 10), Fr(1, 100), Fr(1, 1000)]:
    # CE-old: single source s = 0
    exact = pr(lambda F: 0 in F, 1, p)
    bound = p * p
    print(f"CE-old p={p}: exact={exact} bound={bound} violated={exact > bound}")
    # NV6
    exact6 = pr(lambda F: (0 in F or 3 in F) and (1 in F or 2 in F), 4, p)
    U = 8 * p * p
    print(f"NV6    p={p}: exact={exact6} ({float(exact6):.6e})  U={U} ({float(U):.6e})  ok={exact6 <= U}")
