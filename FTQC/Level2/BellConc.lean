/-
# Level 2: the concatenated Bell-pair check and its validity

`C2 := conc Bell1.circ`: 21,945 qubits, 304 ticks, 959 Steane error corrections. Its validity
(`C2_valid`) is the linear-time check `fastValid` run by the kernel (about 4 minutes), with
`fastValid_sound`.
-/
import FTQC.Level2.Conc
import FTQC.Level2.FastValid
import FTQC.Quantum.Bell1

namespace FTQC

namespace Q

namespace L2

theorem nSlots_bell : nSlots Bell1.circ = 959 := by decide +kernel

theorem concN_bell : concN Bell1.circ = 21945 := by rw [concN, nSlots_bell]

instance : NeZero (concN Bell1.circ) := ⟨by rw [concN_bell]; norm_num⟩

/-- the level-2 Bell-pair check -/
abbrev C2 : Circuit (concN Bell1.circ) := conc Bell1.circ

theorem C2_ticks : C2.ticks.length = 304 := by decide +kernel

theorem C2_fastValid : fastValid C2 = true := by decide +kernel

theorem C2_valid : C2.Valid := fastValid_sound C2 C2_fastValid

end L2

end Q

end FTQC
