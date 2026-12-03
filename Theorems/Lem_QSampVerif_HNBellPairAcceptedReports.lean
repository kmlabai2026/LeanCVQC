import Theorems.Lem_QSampVerif_HNBellPairSignChart

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms.Complexity NativeMeasurement
open scoped Matrix Kronecker

def bellXXReport (lab : Str) (i : Fin 4) : Bool := lab.getD i.val false

def bellZZReport (lab : Str) (i : Fin 4) : Bool := lab.getD (4 + i.val) false

def responsePairParity (shifted : Bool) (raw : Str) (i : Fin 4) : Bool :=
  xor (raw.getD (pairWire shifted i).1.val false) (raw.getD (pairWire shifted i).2.val false)

/-- The exact native predicate of the sign trial, including the length
checking done before the decoded report is used. -/
theorem signConsistency_acceptsReport_eq (shifted mixed : Bool) (lab raw : Str) :
    (signConsistency 9 shifted mixed).acceptsReport lab raw =
      (decide (8 ≤ lab.length ∧ 9 ≤ raw.length) &&
        decide (∀ i : Fin 4, bellZZReport lab i ≠ mixed →
          responsePairParity shifted raw i = xor (bellXXReport lab i) mixed)) := by
  have hCnt : bellCount 9 shifted = 4 := by cases shifted <;> decide
  have hWidth₁ : (signConsistency 9 shifted mixed).first.answerBits = 8 := by
    change 2 * bellCount 9 shifted = 8
    rw [hCnt]
  have hWidth₂ : (signConsistency 9 shifted mixed).second.answerBits = 9 := by cases mixed <;> rfl
  rw [Trial.acceptsReport, Trial.accepts, hWidth₁, hWidth₂]
  have hLen : decide ((lab.take 8).length = 8 ∧ (raw.take 9).length = 9) =
      decide (8 ≤ lab.length ∧ 9 ≤ raw.length) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, decide_eq_true_eq, List.length_take, List.length_take]
    omega
  rw [hLen]
  congr 1
  change decide _ = decide _
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq]
  let L (i : Fin 4) := responsePairParity shifted raw i
  let U (i : Fin 4) := bellXXReport lab i
  let V (i : Fin 4) := bellZZReport lab i
  change (∀ i : Fin (bellCount 9 shifted),
      (lab.take 8).getD (true.toNat * bellCount 9 shifted + i.val) false ≠ mixed →
      xor ((raw.take 9).getD (bellRows 9 shifted i).1.val false)
        ((raw.take 9).getD (bellRows 9 shifted i).2.val false) ≠
            xor ((lab.take 8).getD (false.toNat * bellCount 9 shifted + i.val) false)
              ((lab.take 8).getD (true.toNat * bellCount 9 shifted + i.val) false)) ↔
      ∀ i : Fin 4, V i ≠ mixed → L i = xor (U i) mixed
  simp only [Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul, zero_add]
  have hReindex (i : Fin (bellCount 9 shifted)) :
      let j := Fin.cast hCnt i
      ((lab.take 8).getD (bellCount 9 shifted + i.val) false ≠ mixed →
      xor ((raw.take 9).getD (bellRows 9 shifted i).1.val false)
        ((raw.take 9).getD (bellRows 9 shifted i).2.val false) ≠
          xor ((lab.take 8).getD i.val false) ((lab.take 8).getD (bellCount 9 shifted + i.val) false)) ↔
        (V j ≠ mixed → L j = xor (U j) mixed) := by
    dsimp only
    have hi : i.val < 4 := by simpa only [hCnt] using i.isLt
    have hx : i.val < 8 := by omega
    have hz : bellCount 9 shifted + i.val < 8 := by omega
    have hWire : bellRows 9 shifted i = pairWire shifted (Fin.cast hCnt i) := by
      unfold pairWire
      congr 1
    rw [reportPrefix_getD lab i.val 8 hx, reportPrefix_getD lab (bellCount 9 shifted + i.val) 8 hz,
      reportPrefix_getD raw _ 9 (bellRows 9 shifted i).1.isLt,
      reportPrefix_getD raw _ 9 (bellRows 9 shifted i).2.isLt, hWire]
    have hzz : (lab.getD (bellCount 9 shifted + i.val) false) = V (Fin.cast hCnt i) := by
      simp [V, bellZZReport, hCnt]
    rw [hzz]
    change (V (Fin.cast hCnt i) ≠ mixed → L (Fin.cast hCnt i) ≠
      xor (U (Fin.cast hCnt i)) (V (Fin.cast hCnt i))) ↔ _
    generalize L (Fin.cast hCnt i) = p
    generalize U (Fin.cast hCnt i) = u
    generalize V (Fin.cast hCnt i) = v
    cases p <;> cases u <;> cases v <;> cases mixed <;> decide
  constructor
  · intro h j
    have hh := (hReindex (Fin.cast hCnt.symm j)).1 (h (Fin.cast hCnt.symm j))
    simpa only [Fin.cast_cast, Fin.cast_refl, id_eq] using hh
  · intro h i
    exact (hReindex i).2 (h (Fin.cast hCnt i))

section SumReports

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Grouped local rank-one outcome projectors before the accepted reports
are summed, with no constraint on the unpaired measurement. -/
noncomputable def pairedReportEffect (A B : I → Matrix Bool Bool ℂ) (spectatorAxis : Matrix Bool Bool ℂ)
    (signs : (I → Bool × Bool) × Bool) (report : (I → Bool × Bool) × Bool) :
    Matrix ((I → Bool × Bool) × Bool) ((I → Bool × Bool) × Bool) ℂ :=
  pairFamilyTensor (fun i => controlProjection (A i) (xor (report.1 i).1 (signs.1 i).1) ⊗ₖ
    controlProjection (B i) (xor (report.1 i).2 (signs.1 i).2)) ⊗ₖ
      controlProjection spectatorAxis (xor report.2 signs.2)

private theorem pairedReports_sum {A B : I → Matrix Bool Bool ℂ}
    (check parity : I → Bool) (signs : I → Bool × Bool) :
    (∑ r : I → Bool × Bool, if ∀ i, check i = true → xor (r i).1 (r i).2 = parity i then
      pairFamilyTensor (fun i => controlProjection (A i) (xor (r i).1 (signs i).1) ⊗ₖ
        controlProjection (B i) (xor (r i).2 (signs i).2)) else 0) =
      pairFamilyTensor (fun i => shiftedPairAccept (A i) (B i) (check i) (parity i) (signs i).1 (signs i).2) := by
  classical
  let E (i : I) (o : Bool × Bool) := controlProjection (A i) (xor o.1 (signs i).1) ⊗ₖ
    controlProjection (B i) (xor o.2 (signs i).2)
  let ok (i : I) (o : Bool × Bool) := check i = true → xor o.1 o.2 = parity i
  ext p q
  have hFold (i : I) : shiftedPairAccept (A i) (B i) (check i) (parity i) (signs i).1 (signs i).2 (p i) (q i) =
      ∑ o : Bool × Bool, if ok i o then E i o (p i) (q i) else 0 := by
    simp [shiftedPairAccept, E, ok, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.ite_apply]
  have hProduct (r : I → Bool × Bool) :
      (∏ i, if ok i (r i) then E i (r i) (p i) (q i) else 0) =
        if ∀ i, ok i (r i) then (∏ i, E i (r i) (p i) (q i)) else 0 := by
    by_cases h : ∀ i, ok i (r i)
    · simp [h]
    · rw [if_neg h]
      push Not at h
      obtain ⟨i, hi⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp only [Matrix.sum_apply, Matrix.ite_apply, Matrix.zero_apply, pairFamilyTensor, Matrix.of_apply,
    hFold, Fintype.prod_sum]
  exact Finset.sum_congr rfl (fun r _ => (hProduct r).symm)

/-- Summing all literal grouped reports that pass the pair predicate
gives the product of the per-edge effects, tensored with identity on
the unpaired qubit. -/
theorem pairedReportEffect_accept_sum (A B : I → Matrix Bool Bool ℂ) (spectatorAxis : Matrix Bool Bool ℂ)
    (check parity : I → Bool) (signs : (I → Bool × Bool) × Bool) :
    (∑ r : (I → Bool × Bool) × Bool,
      if ∀ i, check i = true → xor (r.1 i).1 (r.1 i).2 = parity i then
        pairedReportEffect A B spectatorAxis signs r else 0) =
      pairFamilyTensor (fun i => shiftedPairAccept (A i) (B i) (check i) (parity i) (signs.1 i).1 (signs.1 i).2) ⊗ₖ
        (1 : Matrix Bool Bool ℂ) := by
  classical
  let F (p : I → Bool × Bool) := pairFamilyTensor (fun i => controlProjection (A i) (xor (p i).1 (signs.1 i).1) ⊗ₖ
    controlProjection (B i) (xor (p i).2 (signs.1 i).2))
  let ok (p : I → Bool × Bool) := ∀ i, check i = true → xor (p i).1 (p i).2 = parity i
  rw [Fintype.sum_prod_type]
  have hSpec : (∑ t : Bool, controlProjection spectatorAxis (xor t signs.2)) = 1 := by
    cases signs.2 <;> simp [controlProjection, answerSign] <;> module
  have hOuter (p : I → Bool × Bool) :
      (∑ t : Bool, if ok p then pairedReportEffect A B spectatorAxis signs (p, t) else 0) =
        (if ok p then F p else 0) ⊗ₖ (1 : Matrix Bool Bool ℂ) := by
    by_cases hp : ok p
    · simp only [hp, if_true, pairedReportEffect, Fintype.sum_bool]
      rw [← Matrix.kronecker_add]
      simp only [Fintype.sum_bool] at hSpec
      rw [hSpec]
    · simp [hp]
  have hRewrite :
      (∑ p : I → Bool × Bool, ∑ t : Bool,
        if ∀ i, check i = true → xor (p i).1 (p i).2 = parity i then
          pairedReportEffect A B spectatorAxis signs (p, t) else 0) =
        ∑ p, (if ok p then F p else 0) ⊗ₖ (1 : Matrix Bool Bool ℂ) := by
    apply Finset.sum_congr rfl
    intro p _
    simpa only [ok] using hOuter p
  rw [hRewrite]
  have hSum : (∑ p, (if ok p then F p else 0) ⊗ₖ (1 : Matrix Bool Bool ℂ)) =
      (∑ p, if ok p then F p else 0) ⊗ₖ (1 : Matrix Bool Bool ℂ) := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  rw [hSum]
  congr 1
  exact pairedReports_sum check parity signs.1

end SumReports

end QSampVerif.HNTest
