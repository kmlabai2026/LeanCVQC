import Theorems.Lem_QSampVerif_TriorthogonalSyndromeReports
import Theorems.Lem_QSampVerif_TrapCodeReportAggregation

set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ

open TrapCode PauliBinary QAlgorithms
open scoped Matrix Classical

def zeroSyndromePads (v : ℕ) : SyndromeRegisters (Pad (Positions v)) :=
  (fun _ _ => ⟨0,0⟩,fun _ _ => ⟨0,0⟩)

noncomputable def strictZZeroScale (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : Pad (Positions v)) (raw : Report v) : ℂ :=
  if decodeRawZ (strictDecZ (Steane.checks v)) π k raw = some false then zBranchScale v k raw else 0

noncomputable def strictXZeroScale (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : Pad (Positions v)) (raw : Report v) : ℂ :=
  if decodeRawX (strictDecX (Steane.checks v)) π k raw = some false then xBranchScale v k raw else 0

private theorem zeroState_readZ (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : Pad (Positions v)) (raw : Report v) :
    encrypt π k (encodeWithTraps v (fun b (_ : Unit) => if b then 0 else 1)) raw () =
      strictZZeroScale v π k raw := by
  rw [decodeRawZ_branch]
  cases h : decodeRawZ (strictDecZ (Steane.checks v)) π k raw with
  | none => simp [strictZZeroScale,h]
  | some b => cases b <;> simp [strictZZeroScale,zBranchScale,h]

/-- The encoded plus seed has exactly the strict logical-zero
amplitude in the X readout basis. -/
theorem plusState_readX (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : Pad (Positions v)) (raw : Report v) :
    fourier (encrypt π k (encodeWithTraps v (fun b (_ : Unit) => hadamard b false))) raw () =
      strictXZeroScale v π k raw := by
  have hH (b : Bool) : (∑ j, hadamard b j * hadamard j false) = if b = false then 1 else 0 := by
    change (hadamard * hadamard) b false = _
    rw [hadamard_mul_self, Matrix.one_apply]
  rw [decodeRawX_branch]
  cases h : decodeRawX (strictDecX (Steane.checks v)) π k raw with
  | none => simp [strictXZeroScale,h]
  | some b =>
    change xBranchScale v k raw * (∑ j, hadamard b j * hadamard j false) =
      strictXZeroScale v π k raw
    rw [hH]
    cases b <;> simp [strictXZeroScale,h]

/-- The honest post-extraction state has independent zero-syndrome readout
coefficients at the actual 27 Z and 9 X report sites. -/
theorem honestSyndrome_rawFactor (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : SyndromeRegisters (Pad (Positions v))) (raw : SyndromeRegisters (Report v)) :
    referenceSyndromeAmplitude v π k (zeroSyndromePads v) raw =
      (∏ j : Fin 3, ∏ c : Fin 9, strictZZeroScale v π (k.1 j c) (raw.1 j c)) *
      (∏ j : Fin 3, ∏ c : Fin 3, strictXZeroScale v π (k.2 j c) (raw.2 j c)) := by
  unfold referenceSyndromeAmplitude
  simp only [zeroSyndromePads, add_zero, zero_dotProduct, dotProduct_zero,
    PauliBinary.sign, if_true, one_mul]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun c _ => ?_
    exact zeroState_readZ v π (k.1 j c) (raw.1 j c)
  · refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun c _ => ?_
    exact plusState_readX v π (k.2 j c) (raw.2 j c)

/-- Honest strict syndrome verification rejects only zero-amplitude branches. -/
theorem honestSyndrome_reject_zero (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : SyndromeRegisters (Pad (Positions v))) (raw : SyndromeRegisters (Report v))
    (h : ¬zeroSyndromeAccepted v π k raw) :
    referenceSyndromeAmplitude v π k (zeroSyndromePads v) raw = 0 := by
  rw [honestSyndrome_rawFactor]
  unfold zeroSyndromeAccepted at h
  rw [not_and_or] at h
  rcases h with hz | hx
  · obtain ⟨j,hj⟩ := not_forall.mp hz
    obtain ⟨c,hc⟩ := not_forall.mp hj
    have hc' : strictZZeroScale v π (k.1 j c) (raw.1 j c) = 0 := if_neg hc
    have hj' : (∏ c : Fin 9, strictZZeroScale v π (k.1 j c) (raw.1 j c)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ c) hc'
    have hAll : (∏ i : Fin 3, ∏ c : Fin 9, strictZZeroScale v π (k.1 i c) (raw.1 i c)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hj'
    rw [hAll, zero_mul]
  · obtain ⟨j,hj⟩ := not_forall.mp hx
    obtain ⟨c,hc⟩ := not_forall.mp hj
    have hc' : strictXZeroScale v π (k.2 j c) (raw.2 j c) = 0 := if_neg hc
    have hj' : (∏ c : Fin 3, strictXZeroScale v π (k.2 j c) (raw.2 j c)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ c) hc'
    have hAll : (∏ i : Fin 3, ∏ c : Fin 3, strictXZeroScale v π (k.2 i c) (raw.2 i c)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hj'
    rw [hAll, mul_zero]

private theorem strictZZeroScale_weight (v : ℕ) (π : Equiv.Perm (Positions v)) (k : Pad (Positions v)) :
    (∑ raw, ‖strictZZeroScale v π k raw‖ ^ 2) = 1 := by
  have h := zBranchScale_weight v π k false
  rw [reportWeight_eq_sum_ite] at h
  exact (Finset.sum_congr rfl (fun r _ => by
    unfold strictZZeroScale
    split <;> simp)).trans h

private theorem strictXZeroScale_weight (v : ℕ) (π : Equiv.Perm (Positions v)) (k : Pad (Positions v)) :
    (∑ raw, ‖strictXZeroScale v π k raw‖ ^ 2) = 1 := by
  have h := xBranchScale_weight v π k false
  rw [reportWeight_eq_sum_ite] at h
  exact (Finset.sum_congr rfl (fun r _ => by
    unfold strictXZeroScale
    split <;> simp)).trans h

/-- All the original physical syndrome reports have total honest weight
one, for every fixed exact incoming ancilla key table. -/
theorem honestSyndrome_weight (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : SyndromeRegisters (Pad (Positions v))) :
    (∑ raw, ‖referenceSyndromeAmplitude v π k (zeroSyndromePads v) raw‖ ^ 2) = 1 := by
  simp only [honestSyndrome_rawFactor, norm_mul, norm_prod, mul_pow, ← Finset.prod_pow]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have hz :
      (∑ raw : Fin 3 → Fin 9 → Report v,
        ∏ j : Fin 3, ∏ c : Fin 9, ‖strictZZeroScale v π (k.1 j c) (raw j c)‖ ^ 2) = 1 := by
    rw [← Fintype.prod_sum (fun (j : Fin 3) (w : Fin 9 → Report v) =>
      ∏ c : Fin 9, ‖strictZZeroScale v π (k.1 j c) (w c)‖ ^ 2)]
    have hZRow (j : Fin 3) : (∑ w : Fin 9 → Report v,
        ∏ c : Fin 9, ‖strictZZeroScale v π (k.1 j c) (w c)‖ ^ 2) = 1 := by
      rw [← Fintype.prod_sum (fun (c : Fin 9) w => ‖strictZZeroScale v π (k.1 j c) w‖ ^ 2)]
      simp only [strictZZeroScale_weight, Finset.prod_const_one]
    simp only [hZRow, Finset.prod_const_one]
  have hx :
      (∑ raw : Fin 3 → Fin 3 → Report v,
        ∏ j : Fin 3, ∏ c : Fin 3, ‖strictXZeroScale v π (k.2 j c) (raw j c)‖ ^ 2) = 1 := by
    rw [← Fintype.prod_sum (fun (j : Fin 3) (w : Fin 3 → Report v) =>
      ∏ c : Fin 3, ‖strictXZeroScale v π (k.2 j c) (w c)‖ ^ 2)]
    have hXRow (j : Fin 3) : (∑ w : Fin 3 → Report v,
        ∏ c : Fin 3, ‖strictXZeroScale v π (k.2 j c) (w c)‖ ^ 2) = 1 := by
      rw [← Fintype.prod_sum (fun (c : Fin 3) w => ‖strictXZeroScale v π (k.2 j c) w‖ ^ 2)]
      simp only [strictXZeroScale_weight, Finset.prod_const_one]
    simp only [hXRow, Finset.prod_const_one]
  rw [hx, hz, one_mul]

end QSampVerif.TriorthogonalCCZ
