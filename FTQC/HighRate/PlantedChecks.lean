/-
# Adversarial Planted-Defect Regression Checks (`P1`–`P4`)

Every planted defect in the fault-tolerance pipeline must be provably rejected by Lean kernel
certificates:
* **Plant P1 (bad syndrome detector parity)**: swapping a syndrome bit in `p1GadgetBadRows`
  causes `detsOKH = false` (`plant_P1_bad_detector_rejected`), whereas `p1GadgetGoodRows` passes.
* **Plant P2 (unflagged BB18 weight-6 hook collision)**: omitting flag ancillas from the
  parallel `[[18, 4, 4]]` syndrome schedule leaves `detsOKH = true` while universally refuting
  `chkFHLUT ... dec = true` for EVERY `dec : ℕ → ℕ` (`plant_P2_unflagged_bb18_rejected`).
* **Plant P3 (non-causal online decoder)**: window `0` reads classical slot `1` before slot `1`
  is measured at tick `3` (`plant_P3_acausal_decoder_rejected` and `plant_P3_not_causal`).
* **Plant P4 (missing overlap boundary buffer)**: a single-round (`T = 1`) decoder without an
  overlap buffer fails `checkWindowStep` (`plant_P4_missing_boundary_rejected`), whereas an
  overlapping `T = 2` schedule passes (`p4GoodBoundary_accepted`), and carryover + boundary
  measurement fault produces a weight-`2` residual (`plant_P4_single_round_collision`).
-/
import Mathlib
import FTQC.HighRate.DistanceCert
import FTQC.HighRate.SymmetryDP
import FTQC.HighRate.BB18Memory
import FTQC.HighRate.BB18Extractor
import FTQC.HighRate.Adaptive
import FTQC.HighRate.WindowedCluster

namespace FTQC
namespace HR

section PlantedP1

def p1GadgetCirc : CircuitH 3 where
  ticks :=
    [ [.prepZ 0, .prepZ 1, .prepZ 2]
    , [.cx 0 2]
    , [.cx 1 2]
    , [.measZ 0, .measZ 1, .measZ 2]
    ]

def p1GadgetGoodRows : List ℕ := [4]
def p1GadgetGoodCerts : List ℕ := [7]
def p1GadgetBadRows : List ℕ := [6]

theorem p1Gadget_valid_detector :
    detsOKH p1GadgetCirc.locs p1GadgetGoodRows p1GadgetGoodCerts = true := by
  decide +kernel

theorem plant_P1_bad_detector_rejected :
    detsOKH p1GadgetCirc.locs p1GadgetBadRows p1GadgetGoodCerts = false := by
  decide +kernel

end PlantedP1

section PlantedP2

def p2UnflaggedCirc : CircuitH 45 where
  ticks := [
  [.prepZ 0, .prepZ 1, .prepZ 2, .prepZ 3, .prepZ 4, .prepZ 5, .prepZ 6, .prepZ 7, .prepZ 8, .prepZ 9, .prepZ 10, .prepZ 11, .prepZ 12, .prepZ 13, .prepZ 14, .prepZ 15, .prepZ 16, .prepZ 17],
  [.prepX 18, .prepX 19, .prepX 20, .prepX 21, .prepX 22, .prepX 23, .prepX 24, .prepX 25, .prepX 26],
  [.cx 18 0, .cx 19 1, .cx 21 3, .cx 22 4, .cx 26 2],
  [.cx 18 1, .cx 19 2, .cx 20 0, .cx 21 4, .cx 22 5, .cx 23 3, .cx 26 6],
  [.cx 18 3, .cx 19 4, .cx 20 2, .cx 21 6, .cx 22 7, .cx 23 5, .cx 24 0, .cx 25 1, .cx 26 8],
  [.cx 18 9, .cx 20 5, .cx 22 10, .cx 23 8, .cx 24 6, .cx 25 7, .cx 26 14],
  [.cx 18 11, .cx 19 9, .cx 20 10, .cx 22 12, .cx 24 7, .cx 25 8, .cx 26 16],
  [.cx 18 15, .cx 19 10, .cx 20 11, .cx 21 9, .cx 22 13, .cx 24 12, .cx 26 17],
  [.measX 18, .cx 19 16, .cx 20 17, .cx 21 12, .measX 22, .cx 23 11, .cx 24 15, .cx 25 13, .measX 26],
  [.measX 19, .measX 20, .cx 21 14, .cx 23 13, .cx 24 17, .cx 25 15],
  [.measX 21, .cx 23 14, .measX 24, .cx 25 16],
  [.measX 23, .measX 25],
  [.prepX 27, .prepX 28, .prepX 29, .prepX 30, .prepX 31, .prepX 32, .prepX 33, .prepX 34, .prepX 35],
  [.cx 27 0, .cx 28 1, .cx 30 3, .cx 31 4, .cx 35 2],
  [.cx 27 1, .cx 28 2, .cx 29 0, .cx 30 4, .cx 31 5, .cx 32 3, .cx 35 6],
  [.cx 27 3, .cx 28 4, .cx 29 2, .cx 30 6, .cx 31 7, .cx 32 5, .cx 33 0, .cx 34 1, .cx 35 8],
  [.cx 27 9, .cx 29 5, .cx 31 10, .cx 32 8, .cx 33 6, .cx 34 7, .cx 35 14],
  [.cx 27 11, .cx 28 9, .cx 29 10, .cx 31 12, .cx 33 7, .cx 34 8, .cx 35 16],
  [.cx 27 15, .cx 28 10, .cx 29 11, .cx 30 9, .cx 31 13, .cx 33 12, .cx 35 17],
  [.measX 27, .cx 28 16, .cx 29 17, .cx 30 12, .measX 31, .cx 32 11, .cx 33 15, .cx 34 13, .measX 35],
  [.measX 28, .measX 29, .cx 30 14, .cx 32 13, .cx 33 17, .cx 34 15],
  [.measX 30, .cx 32 14, .measX 33, .cx 34 16],
  [.measX 32, .measX 34],
  [.prepZ 36, .prepZ 37, .prepZ 38, .prepZ 39, .prepZ 40, .prepZ 41, .prepZ 42, .prepZ 43, .prepZ 44],
  [.cx 0 36, .cx 1 37, .cx 3 39, .cx 4 40, .cx 2 44],
  [.cx 1 36, .cx 2 37, .cx 0 38, .cx 4 39, .cx 5 40, .cx 3 41, .cx 6 44],
  [.cx 3 36, .cx 4 37, .cx 2 38, .cx 6 39, .cx 7 40, .cx 5 41, .cx 0 42, .cx 1 43, .cx 8 44],
  [.cx 9 36, .cx 5 38, .cx 10 40, .cx 8 41, .cx 6 42, .cx 7 43, .cx 14 44],
  [.cx 11 36, .cx 9 37, .cx 10 38, .cx 12 40, .cx 7 42, .cx 8 43, .cx 16 44],
  [.cx 15 36, .cx 10 37, .cx 11 38, .cx 9 39, .cx 13 40, .cx 12 42, .cx 17 44],
  [.measZ 36, .cx 16 37, .cx 17 38, .cx 12 39, .measZ 40, .cx 11 41, .cx 15 42, .cx 13 43, .measZ 44],
  [.measZ 37, .measZ 38, .cx 14 39, .cx 13 41, .cx 17 42, .cx 15 43],
  [.measZ 39, .cx 14 41, .measZ 42, .cx 16 43],
  [.measZ 41, .measZ 43],
  [.measZ 0, .measZ 1, .measZ 2, .measZ 3, .measZ 4, .measZ 5, .measZ 6, .measZ 7, .measZ 8, .measZ 9, .measZ 10, .measZ 11, .measZ 12, .measZ 13, .measZ 14, .measZ 15, .measZ 16, .measZ 17]
]

def p2UnflaggedPackedLit : List ℕ :=[
  0, 16, 32, 48, 64, 80, 96, 112, 128, 144, 160, 176,
  192, 208, 224, 240, 256, 272, 289, 305, 321, 337, 353, 369,
  385, 401, 417, 9, 25, 41, 57, 73, 89, 105, 121, 137,
  153, 169, 185, 201, 217, 233, 249, 265, 281, 296, 65848, 196952,
  262504, 131496, 89, 105, 121, 137, 153, 169, 185, 201, 217, 233,
  249, 265, 281, 329, 377, 393, 409, 65832, 131384, 328, 262488, 328040,
  196984, 393640, 121, 137, 153, 169, 185, 201, 217, 233, 249, 265,
  281, 393, 409, 196904, 262456, 131400, 393560, 459112, 328056, 392, 65944, 524712,
  153, 169, 185, 201, 217, 233, 249, 265, 281, 590120, 328008, 655720,
  524664, 393608, 459160, 917928, 9, 25, 41, 57, 73, 185, 201, 217,
  249, 265, 281, 313, 345, 721192, 590136, 655688, 786792, 459144, 524696, 1049000,
  9, 25, 41, 57, 73, 89, 105, 217, 233, 249, 281, 345,
  377, 983336, 655672, 721224, 590168, 852328, 786824, 1114536, 9, 25, 41, 57,
  73, 89, 105, 121, 137, 233, 265, 377, 409, 299, 1048888, 1114440,
  786776, 363, 721272, 983432, 852376, 427, 9, 25, 41, 57, 73, 89,
  105, 121, 137, 153, 169, 233, 315, 331, 917848, 852344, 1114504, 983448,
  9, 25, 41, 57, 73, 89, 105, 121, 137, 153, 169, 185,
  201, 265, 347, 917880, 395, 1048984, 9, 25, 41, 57, 73, 89,
  105, 121, 137, 153, 169, 185, 201, 217, 249, 281, 379, 411,
  9, 25, 41, 57, 73, 89, 105, 121, 137, 153, 169, 185,
  201, 217, 233, 249, 265, 281, 433, 449, 465, 481, 497, 513,
  529, 545, 561, 9, 25, 41, 57, 73, 89, 105, 121, 137,
  153, 169, 185, 201, 217, 233, 249, 265, 281, 440, 65992, 197096,
  262648, 131640, 89, 105, 121, 137, 153, 169, 185, 201, 217, 233,
  249, 265, 281, 473, 521, 537, 553, 65976, 131528, 472, 262632, 328184,
  197128, 393784, 121, 137, 153, 169, 185, 201, 217, 233, 249, 265,
  281, 537, 553, 197048, 262600, 131544, 393704, 459256, 328200, 536, 66088, 524856,
  153, 169, 185, 201, 217, 233, 249, 265, 281, 590264, 328152, 655864,
  524808, 393752, 459304, 918072, 9, 25, 41, 57, 73, 185, 201, 217,
  249, 265, 281, 457, 489, 721336, 590280, 655832, 786936, 459288, 524840, 1049144,
  9, 25, 41, 57, 73, 89, 105, 217, 233, 249, 281, 489,
  521, 983480, 655816, 721368, 590312, 852472, 786968, 1114680, 9, 25, 41, 57,
  73, 89, 105, 121, 137, 233, 265, 521, 553, 443, 1049032, 1114584,
  786920, 507, 721416, 983576, 852520, 571, 9, 25, 41, 57, 73, 89,
  105, 121, 137, 153, 169, 233, 459, 475, 917992, 852488, 1114648, 983592,
  9, 25, 41, 57, 73, 89, 105, 121, 137, 153, 169, 185,
  201, 265, 491, 918024, 539, 1049128, 9, 25, 41, 57, 73, 89,
  105, 121, 137, 153, 169, 185, 201, 217, 249, 281, 523, 555,
  9, 25, 41, 57, 73, 89, 105, 121, 137, 153, 169, 185,
  201, 217, 233, 249, 265, 281, 576, 592, 608, 624, 640, 656,
  672, 688, 704, 9, 25, 41, 57, 73, 89, 105, 121, 137,
  153, 169, 185, 201, 217, 233, 249, 265, 281, 2359304, 2424856, 2555960,
  2621512, 2883624, 89, 105, 121, 137, 153, 169, 185, 201, 217, 233,
  249, 265, 281, 617, 665, 681, 697, 2359320, 2424872, 2490376, 2555976, 2621528,
  2687032, 2883688, 121, 137, 153, 169, 185, 201, 217, 233, 249, 265,
  281, 681, 697, 2359352, 2424904, 2490408, 2556008, 2621560, 2687064, 2752520, 2818072, 2883720,
  153, 169, 185, 201, 217, 233, 249, 265, 281, 2359448, 2490456, 2621608,
  2687112, 2752616, 2818168, 2883816, 9, 25, 41, 57, 73, 185, 201, 217,
  249, 265, 281, 601, 633, 2359480, 2424984, 2490536, 2621640, 2752632, 2818184, 2883848,
  9, 25, 41, 57, 73, 89, 105, 217, 233, 249, 281, 633,
  665, 2359544, 2425000, 2490552, 2556056, 2621656, 2752712, 2883864, 9, 25, 41, 57,
  73, 89, 105, 121, 137, 233, 265, 665, 697, 586, 2425096, 2490648,
  2556104, 650, 2687160, 2752760, 2818264, 714, 9, 25, 41, 57, 73, 89,
  105, 121, 137, 153, 169, 233, 602, 618, 2556136, 2687192, 2752792, 2818296,
  9, 25, 41, 57, 73, 89, 105, 121, 137, 153, 169, 185,
  201, 265, 634, 2687208, 682, 2818312, 9, 25, 41, 57, 73, 89,
  105, 121, 137, 153, 169, 185, 201, 217, 249, 281, 666, 698,
  9, 25, 41, 57, 73, 89, 105, 121, 137, 153, 169, 185,
  201, 217, 233, 249, 265, 281, 10, 26, 42, 58, 74, 90,
  106, 122, 138, 154, 170, 186, 202, 218, 234, 250, 266, 282
]

def p2SynRows : List ℕ :=[
  134479872, 268959744, 537919488, 1075838976, 2151677952, 4303355904,
  8606711808, 17213423616, 34426847232, 68719476736, 68719512075, 137438953472,
  137439020566, 274877906944, 274878041125, 549755813888, 549755834968, 1099511627776,
  1099511641264, 2199023255552, 2199023282472, 4398046511104, 4398046679233, 8796093022208,
  8796093129090, 17592186044416, 17592186257732
]

def p2SynCerts : List ℕ :=[
  134479872, 268959744, 537919488, 1075838976, 2151677952, 4303355904,
  8606711808, 17213423616, 34426847232, 68719512075, 68719476736, 137439020566,
  137438953472, 274878041125, 274877906944, 549755834968, 549755813888, 1099511641264,
  1099511627776, 2199023282472, 2199023255552, 4398046679233, 4398046511104, 8796093129090,
  8796093022208, 17592186257732, 17592186044416
]

def p2OutRows : List ℕ :=[
  8218, 233489, 192513, 196611
]

theorem p2Unflagged_packed_eq : p2UnflaggedCirc.locs.map packOp = p2UnflaggedPackedLit := by
  rw [← fastPackedLocs_eq]; decide +kernel

theorem p2Unflagged_valid : p2UnflaggedCirc.Valid :=
  fastValid_sound p2UnflaggedCirc (by decide +kernel)

theorem p2Unflagged_cxok : CXOkH p2UnflaggedCirc :=
  packedCxOK_sound p2UnflaggedCirc (by decide) (by rw [p2Unflagged_packed_eq]; decide +kernel)

theorem p2Unflagged_detsOK : detsOKH p2UnflaggedCirc.locs p2SynRows p2SynCerts = true :=
  packedVecDetsOKH_sound (by decide) _ _ _ (by rw [p2Unflagged_packed_eq]; decide +kernel)

theorem p2Unflagged_collision_ok :
    checkCollisionWitness 45 p2SynRows p2OutRows p2UnflaggedCirc.locs
      334 536870944 0
      419 17179901952 0 = true :=
  packedCheckCollisionWitness_sound (by decide) _ _ _ _ _ _ _ _ _ (by rw [p2Unflagged_packed_eq]; decide +kernel)

theorem plant_P2_unflagged_bb18_rejected :
    ∀ dec : ℕ → ℕ, (chkFHLUT 45 p2SynRows p2OutRows dec p2UnflaggedCirc.locs).1 = false :=
  chkFHLUT_false_of_collision p2SynRows p2OutRows p2UnflaggedCirc.locs p2Unflagged_cxok
    334 536870944 0
    419 17179901952 0 p2Unflagged_collision_ok

end PlantedP2

section PlantedP3

def p3Circ : CircuitH 2 where
  ticks :=
    [ [.prepZ 0, .prepZ 1]
    , [.measZ 0]
    , []
    , [.measZ 1]
    ]

def p3CausalGoodProto : AdaptiveProtocol 2 2 Bool where
  winTick := fun w => if w.val = 0 then 2 else 4
  winReadSlots := fun w => if w.val = 0 then [0] else [0, 1]
  branchCirc := fun _ => p3Circ
  extractBranch := fun _ w => w.val = 0

def p3AcausalProto : AdaptiveProtocol 2 2 Bool where
  winTick := fun w => if w.val = 0 then 2 else 4
  winReadSlots := fun w => if w.val = 0 then [1] else [0, 1]
  branchCirc := fun _ => p3Circ
  extractBranch := fun _ w => w.val = 0

theorem p3CausalGood_accepted : p3CausalGoodProto.causalOK p3Circ = true := by
  decide +kernel

theorem p3CausalGood_causal : p3CausalGoodProto.Causal p3Circ :=
  (p3CausalGoodProto.causalOK_iff p3Circ).mp p3CausalGood_accepted

theorem plant_P3_acausal_decoder_rejected : p3AcausalProto.causalOK p3Circ = false := by
  decide +kernel

theorem plant_P3_not_causal : ¬ p3AcausalProto.Causal p3Circ := by
  rw [← p3AcausalProto.causalOK_iff p3Circ, plant_P3_acausal_decoder_rejected]
  decide

end PlantedP3

section PlantedP4

def p4Commit (s : ℕ) : ℕ × ℕ :=
  if s = 1 then (1, 0)
  else if s = 3 then (2, 0)
  else if s = 2 then (4, 0)
  else (0, 0)

def p4SingleFaults : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 0), (1, 1, 0), (3, 2, 0), (2, 4, 0), (1, 0, 0), (3, 0, 0), (2, 0, 0)]

theorem p4GoodBoundary_accepted :
    checkWindowStep 3 2 [(0, 0)] p4SingleFaults p4Commit = true := by
  decide +kernel

theorem plant_P4_missing_boundary_rejected :
    checkWindowStep 3 1 [(0, 0)] p4SingleFaults p4Commit = false := by
  decide +kernel

theorem plant_P4_single_round_collision :
    checkWindowStep 3 2 [(2, 3)] [(1, 0, 0)] p4Commit = false ∧
      maskWeight 3 (2 ^^^ 0 ^^^ (p4Commit (3 ^^^ 1)).1) = 2 := by
  decide +kernel

end PlantedP4

end HR
end FTQC

#print axioms FTQC.HR.random_tv_le
#print axioms FTQC.HR.ft_of_distance_linear
#print axioms FTQC.HR.ft_of_circuit_distance
#print axioms FTQC.HR.ft_of_checksH_t1
#print axioms FTQC.HR.orbitRefCert_sound
#print axioms FTQC.HR.ft_of_checksH_t1_cosets
#print axioms FTQC.HR.born_half_of_sym
#print axioms FTQC.HR.bb18Mem_ideal
#print axioms FTQC.HR.bb18Mem_tv_bound
#print axioms FTQC.HR.bb18Mem_D_nontrivial
#print axioms FTQC.HR.bb18Mem_nonvacuous
#print axioms FTQC.HR.bb18Ext_born_half
#print axioms FTQC.HR.bb18Ext_tv_bound
#print axioms FTQC.HR.bb18Ext_D_nontrivial
#print axioms FTQC.HR.bb18Ext_nonvacuous
#print axioms FTQC.HR.p1Gadget_valid_detector
#print axioms FTQC.HR.plant_P1_bad_detector_rejected
#print axioms FTQC.HR.plant_P2_unflagged_bb18_rejected
#print axioms FTQC.HR.p3CausalGood_causal
#print axioms FTQC.HR.plant_P3_acausal_decoder_rejected
#print axioms FTQC.HR.plant_P3_not_causal
#print axioms FTQC.HR.p4GoodBoundary_accepted
#print axioms FTQC.HR.plant_P4_missing_boundary_rejected
#print axioms FTQC.HR.plant_P4_single_round_collision
