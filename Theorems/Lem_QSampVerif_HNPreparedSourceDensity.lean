import Theorems.Lem_QSampVerif_HNBasisEPRProduct
import Theorems.Lem_QSampVerif_SourceBank

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

private abbrev bankPrefix : Fin 9 ↪ Fin 11 := Fin.castLEEmb (by decide)

private def fixedBit (a : Qubits 9) (j : Fin 11) (b : Bool) : Bool :=
  if h : j.val < 9 then b == a ⟨j.val, h⟩ else true

private theorem fixedBit_bank (a : Qubits 9) (j : Fin 9) (b : Bool) :
    fixedBit a (bankPrefix j) b = (b == a j) := dif_pos j.isLt

private theorem fixedBit_tail (a : Qubits 9) (j : Fin 2) (b : Bool) :
    fixedBit a (Fin.natAdd 9 j) b = true :=
  dif_neg (by change ¬9 + j.val < 9; omega)

private theorem fixedBit_report (a : Qubits 9) (x : Qubits 11) :
    bodyReport (basisOutcome x) = List.ofFn a ↔ ∀ j, fixedBit a j (x j) = true := by
  rw [basisOutcome_report, List.ofFn_injective.eq_iff]
  constructor
  · intro h j
    by_cases hj : j.val < 9
    · let i : Fin 9 := ⟨j.val, hj⟩
      have he : bankPrefix i = j := Fin.ext rfl
      rw [← he, fixedBit_bank]
      exact beq_iff_eq.mpr (congrFun h i)
    · exact dif_neg hj
  · intro h
    funext i
    have he := h (bankPrefix i)
    rw [fixedBit_bank] at he
    exact beq_iff_eq.mp he

/-- The native mixed-basis readout's branch effect is the product of the
nine selected source projectors and the identity on the two shared auxiliaries. -/
theorem mixedBasis_label_effect (w : Fin 9 → Axis) (a : Qubits 9) (i j : Qubits 11) :
    nativeSeedEffect basisBodyFit (basisCircuit fixedBasisLayout (.mixed w))
      (fun x => decide (bodyReport x = List.ofFn a)) i j =
    sourceBankState w a (i ∘ bankPrefix) (j ∘ bankPrefix) *
      ∏ t : Fin 2, (1 : Matrix Bool Bool ℂ) (i (Fin.natAdd 9 t)) (j (Fin.natAdd 9 t)) := by
  let b : Basis 9 := .mixed w
  let U := nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout b)
  let f (x : Qubits secondBodyWidth) :=
    if bodyReport x = List.ofFn a then star (U x i) * U x j else 0
  have hView : nativeSeedEffect basisBodyFit (basisCircuit fixedBasisLayout b)
      (fun x => decide (bodyReport x = List.ofFn a)) i j = ∑ x, f x := by
    simp only [nativeSeedEffect, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [reportRows, Matrix.of_apply, f, decide_eq_true_eq]
    by_cases hx : bodyReport x = List.ofFn a
    · simp only [if_pos hx]
      rfl
    · simp only [if_neg hx, star_zero, zero_mul]
  let image := Finset.univ.map basisOutcome
  have hImage : (∑ x ∈ image, f x) = ∑ x, f x := by
    apply Finset.sum_subset (Finset.subset_univ image)
    intro x _ hx
    have hNot : x ∉ Set.range basisOutcome := by
      rintro ⟨r, rfl⟩
      exact hx (Finset.mem_map.mpr ⟨r, Finset.mem_univ _, rfl⟩)
    have hi : U x i = 0 := basisSeed_outside b x i hNot
    simp [f, hi]
  let F (t : Fin 11) (z : Bool) :=
    if fixedBit a t z then star (basisLocal b t z (i t)) * basisLocal b t z (j t) else 0
  have hRow (x : Qubits 11) : f (basisOutcome x) = ∏ t, F t (x t) := by
    unfold f
    rw [show U (basisOutcome x) i = _ from basisSeed_tensor b x i,
      show U (basisOutcome x) j = _ from basisSeed_tensor b x j]
    by_cases hx : bodyReport (basisOutcome x) = List.ofFn a
    · rw [if_pos hx, star_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro t _
      exact (if_pos ((fixedBit_report a x).mp hx t)).symm
    · rw [if_neg hx]
      obtain ⟨t, ht⟩ := not_forall.mp (fun hp => hx ((fixedBit_report a x).mpr hp))
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)
  rw [hView, ← hImage, Finset.sum_map]
  change (∑ x : Qubits 11, f (basisOutcome x)) = _
  simp_rw [hRow]
  rw [← Fintype.prod_sum F, Fin.prod_univ_add (a := 9) (b := 2) (fun t => ∑ z, F t z)]
  change (∏ t : Fin 9, ∑ z, F (bankPrefix t) z) * (∏ t : Fin 2, ∑ z, F (Fin.natAdd 9 t) z) = _
  apply congrArg₂ (· * ·)
  · simp only [sourceBankState, Matrix.of_apply, Function.comp_apply]
    apply Finset.prod_congr rfl
    intro t _
    have hLocal : basisLocal b (bankPrefix t) = bobLocalMeasurement (w t) := basisLocal_bank b t
    simp only [F, hLocal, fixedBit_bank, beq_iff_eq]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    rw [← bobLocalMeasurement_dyad (w t) (a t)]
    rfl
  · apply Finset.prod_congr rfl
    intro t _
    have h := congrFun (congrFun (basisLocal_unitary b (Fin.natAdd 9 t)) (i (Fin.natAdd 9 t))) (j (Fin.natAdd 9 t))
    simpa only [F, fixedBit_tail, if_true, Matrix.mul_apply, Matrix.conjTranspose_apply] using h

private def appendAux (a : Qubits 9) (r : Qubits 2) : Qubits 11 :=
  @Fin.addCases 9 2 (fun _ => Bool) a r

/-- Trace out only the two auxiliary EPR halves on the honest source side. -/
def traceSourceAux (D : Matrix (Qubits 11) (Qubits 11) ℂ) : Matrix (Qubits 9) (Qubits 9) ℂ :=
  Matrix.of fun i j => ∑ a : Qubits 2, D (appendAux i a) (appendAux j a)

/-- The actual fixed preparation circuit yields the original nine-qubit
source bank in each outcome branch with the exact uniform branch weight. -/
theorem sourcePreparation_density (w : Fin 9 → Axis) (a : Qubits 9) :
    traceSourceAux (sourceReportDensity (preparationQuestion 9 w) (List.ofFn a)) =
      ((2 : ℂ)⁻¹ ^ 9) • sourceBankState w a := by
  have hSize : (preparationQuestion 9 w).jointSize ≤ 3 := by change 0 ≤ 3; decide
  rw [sourceReportDensity_eq _ hSize]
  ext i j
  simp only [traceSourceAux, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  change (∑ r : Qubits 2, ((2 : ℂ)⁻¹ ^ 11) *
    nativeSeedEffect basisBodyFit (basisCircuit fixedBasisLayout (.mixed w))
      (fun x => decide (bodyReport x = List.ofFn a)) (appendAux i r) (appendAux j r)) =
    (2 : ℂ)⁻¹ ^ 9 * sourceBankState w a i j
  simp_rw [mixedBasis_label_effect w a]
  have hRestrict (x : Qubits 9) (r : Qubits 2) : appendAux x r ∘ bankPrefix = x := by
    funext t
    exact @Fin.addCases_left 9 2 (fun _ => Bool) x r t
  simp only [hRestrict]
  have hTail (x y : Qubits 9) (r : Qubits 2) :
      (∏ t : Fin 2, (1 : Matrix Bool Bool ℂ) (appendAux x r (Fin.natAdd 9 t))
        (appendAux y r (Fin.natAdd 9 t))) = 1 := by
    simp [appendAux, Fin.addCases_right, Matrix.one_apply]
  simp only [hTail, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul]
  norm_num
  ring

end

end QSampVerif.HNTest.NativeMeasurement
