/-
# Level 2: location types

A level-1 location (an operation or an idle) becomes one level-2 instance: its rectangle followed
by the Steane error corrections of its output blocks, as one combined template on `m` local
qubits. `LType` bundles a type's data:

* `tpl`, `rows`, `steps`: the combined ticks, detector rows, correction steps;
* `blk`: the offset of the data block of each of the location's `nq` level-1 qubits;
* `inb`, `outb`: the offsets of the input blocks (live before the location) and output blocks
  (live after it);
* `fresh`: the mask of the local qubits prepared inside the template;
* `l1`: the level-1 operation on the location's local level-1 qubits;
* `kinds`: the logical output patterns covered (`1`: Z type only, `2`: X type only, `3`: all);
* `certs`: the certificates of the compositional detector proof (see `LCert`).
-/
import FTQC.Level2.Templates

namespace FTQC.Q.L2

/-- the data of a location type -/
structure LType where
  m : ℕ
  nq : ℕ
  tpl : List (List OpN)
  rows : List (List ℕ)
  steps : List CStep
  blk : List ℕ
  inb : List ℕ
  outb : List ℕ
  fresh : ℕ
  l1 : List OpN
  kinds : ℕ
  certs : List LCert

end FTQC.Q.L2
