import Theorems.Lem_QSampVerif_HNParityWordStability
import Theorems.Lem_QSampVerif_HNMixedParityProducts

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def axisRestriction (axes : Fin 9 → Axis) (a : Qubits 9) (w : Axis) : Qubits 9 :=
  fun i => a i && decide (axes i = w)

def mixedBasisTestedParities (axes : Fin 9 → Axis) (a : Qubits 9) : List TestedParity :=
  [(false, 0, axisRestriction axes a X), (false, 1, axisRestriction axes a Y),
    (false, 2, axisRestriction axes a Z), (true, 1, axisRestriction axes a F), (true, 2, axisRestriction axes a G)]

def parityMaskXor : List TestedParity → Qubits 9
  | [] => fun _ => false
  | p :: ps => fun i => xor (p.factor.2 i) (parityMaskXor ps i)

theorem mixedBasisTestedParities_mask (axes : Fin 9 → Axis) (a : Qubits 9) :
    parityMaskXor (mixedBasisTestedParities axes a) = a := by
  funext i
  have hi : axes i = X ∨ axes i = Y ∨ axes i = Z ∨ axes i = F ∨ axes i = G := by
    have h : ∀ w : Axis, w = X ∨ w = Y ∨ w = Z ∨ w = F ∨ w = G := by decide
    exact h (axes i)
  rcases hi with h | h | h | h | h <;> cases ha : a i <;>
    simp [mixedBasisTestedParities, parityMaskXor, TestedParity.factor, axisRestriction, h, ha, X, Y, Z, F, G]

theorem mixedBasisTestedParities_align (axes : Fin 9 → Axis) (a : Qubits 9) (p : TestedParity)
    (hp : p ∈ mixedBasisTestedParities axes a) (i : Fin 9) (hi : p.factor.2 i = true) : axes i = p.factor.1 := by
  simp only [mixedBasisTestedParities, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    simp only [TestedParity.factor, axisRestriction, Bool.and_eq_true, decide_eq_true_eq] at hi <;> exact hi.2

noncomputable def mixedParityProduct {n : ℕ} (B : RoundStep n) (axes : Fin 9 → Axis) : List TestedParity → Matrix (Qubits n) (Qubits n) ℂ
  | [] => 1
  | p :: ps => mixedParityMatrix B axes p.factor.2 * mixedParityProduct B axes ps

private theorem mixedParityMatrix_zero {n : ℕ} (B : RoundStep n) (axes : Fin 9 → Axis) :
    mixedParityMatrix B axes (fun _ => false) = 1 := by
  have h : reportMask (w := B.outW.length) (fun _ : Fin 9 => false) = [] := by simp [reportMask]
  unfold mixedParityMatrix
  rw [h]
  simp [RoundStep.responseSign, RoundStep.responseEffect, parityReport]

theorem mixedParityProduct_xor {n : ℕ} (B : RoundStep n) (axes : Fin 9 → Axis) (xs : List TestedParity) :
    mixedParityProduct B axes xs = mixedParityMatrix B axes (parityMaskXor xs) := by
  induction xs with
  | nil => exact (mixedParityMatrix_zero B axes).symm
  | cons p ps ih => simp only [mixedParityProduct, ih, mixedParityMatrix_xor, parityMaskXor]

noncomputable def mixedBasisDecompositionLoss (bits : ℕ) (ε η : ℝ) (count : ℕ) : ℝ :=
  (4 : ℝ)^count * (48 * sourceLocalLoss bits ε η + 16 * η)

theorem mixedParityProduct_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (axes : Fin 9 → Axis) (xs : List TestedParity) (hLen : xs.length ≤ 5)
    (hAlign : ∀ p ∈ xs, ∀ i, p.factor.2 i = true → axes i = p.factor.1) :
    sourceQuestionError S κ L first prep q (mixedParityProduct B axes xs - largeParityProduct B (xs.map TestedParity.factor)) ≤
      mixedBasisDecompositionLoss bits ε η xs.length := by
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let rLoss := 16 * δ + 4 * η
  let sLoss := 32 * δ + 12 * η
  have hδ : 0 ≤ δ := by dsimp [δ, sourceLocalLoss]; positivity
  have hr : 0 ≤ rLoss := by dsimp only [rLoss]; positivity
  have hs : 0 ≤ sLoss := by dsimp only [sLoss]; positivity
  have hLoss : rLoss + sLoss = 48 * δ + 16 * η := by dsimp only [rLoss, sLoss]; ring
  have hLarge : largeParityGateBudget B ≤ mixedRigidityGateBudget B := by
    unfold mixedRigidityGateBudget rigidityGateBudget conjugationGateBudget
    omega
  induction xs with
  | nil =>
    change E (1 - 1) ≤ mixedBasisDecompositionLoss bits ε η 0
    rw [sub_self]
    have hZero : E 0 = 0 := by simp [E, sourceQuestionError, bornWeight]
    rw [hZero]
    change 0 ≤ (4 : ℝ)^0 * (48 * δ + 16 * η)
    positivity
  | cons p ps ih =>
    let M := mixedParityMatrix B axes p.factor.2
    let W := pauliBasisMatrix B p.factor.1 p.factor.2
    let MP := mixedParityProduct B axes ps
    let WP := largeParityProduct B (ps.map TestedParity.factor)
    let D := M - W
    let k := (2 : ℝ)^ps.length
    let m := (4 : ℝ)^ps.length
    have hTail : ps.length ≤ 4 := by rw [List.length_cons] at hLen; omega
    have hNeg (D : Matrix (Qubits n) (Qubits n) ℂ) : E (-D) = E D := by
      simpa only [answerSign, if_true, neg_one_smul] using sourceQuestionError_sign S κ L first prep q D true
    have hBase : E D ≤ rLoss := by
      have h : E (W - M) ≤ rLoss := mixedParity_error_of_score S κ L bits first B prep decode ε η hChsh hScore
        (hHide.mono hLarge) hOut q hFit p.factor.1 axes p.factor.2 (hAlign p (List.mem_cons_self ..))
      change E (M - W) ≤ _
      rwa [← neg_sub W M, hNeg]
    let u := mixedParityWord B axes p.factor.2
    let v := pauliBasisWord B p.factor.1 p.factor.2
    have hU : numInstr u ≤ parityFactorBudget B := mixedParityWord_numInstr_le _ _ _
    have hV : numInstr v ≤ parityFactorBudget B := pauliBasisWord_numInstr_le _ _ _
    have hCap : numInstr u + numInstr v + 2 * ps.length * parityFactorBudget B ≤ mixedRigidityGateBudget B := by
      have hh := Nat.mul_le_mul_right (parityFactorBudget B) (Nat.mul_le_mul_left 2 hTail)
      unfold mixedRigidityGateBudget
      omega
    have hRun (z : QState n) : runLayered u z - runLayered v z = D *ᵥ z := by
      simp only [u, v, D, M, W, mixedParityWord_run, pauliBasisWord_run, Matrix.sub_mulVec]
    have h := largeParity_suffix_insert_of_score S κ L bits first B prep decode ε η hChsh hScore
      (mixedRigidityGateBudget B) hHide hOut q hFit ps u v D hRun hCap
    change E (D * WP) ≤ k * E D + (k - 1) * sLoss at h
    have hk₀ : 0 ≤ k := by dsimp [k]; positivity
    have hFactor : E (D * WP) ≤ k * (rLoss + sLoss) := by
      have hM := mul_le_mul_of_nonneg_left hBase hk₀
      linarith only [h, hM, hs]
    have hkm : k ≤ m := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hF : E (D * WP) ≤ m * (rLoss + sLoss) :=
      hFactor.trans (mul_le_mul_of_nonneg_right hkm (add_nonneg hr hs))
    have hRest := ih (hTail.trans (by decide)) (fun t ht => hAlign t (List.mem_cons_of_mem _ ht))
    have hR : E (MP - WP) ≤ m * (rLoss + sLoss) := by
      change E (MP - WP) ≤ m * (48 * δ + 16 * η) at hRest
      rwa [hLoss]
    have hIso : Mᴴ * M = 1 := mixedParityMatrix_isometry _ _ _
    have hLeft : E (M * (MP - WP)) = E (MP - WP) := sourceQuestionError_left_iso _ _ _ _ _ _ _ _ hIso
    have hEq : M * MP - W * WP = D * WP + M * (MP - WP) := by unfold D; noncomm_ring
    have ht : E (D * WP + M * (MP - WP)) ≤ 2 * E (D * WP) + 2 * E (M * (MP - WP)) :=
      sourceQuestionError_add_le _ _ _ _ _ _ _ _
    change E (M * MP - W * WP) ≤ (4 : ℝ)^(ps.length + 1) * (48 * δ + 16 * η)
    rw [hEq, pow_succ, ← hLoss]
    rw [hLeft] at ht
    change E (D * WP + M * (MP - WP)) ≤ m * 4 * (rLoss + sLoss)
    linarith only [ht, hF, hR]

end QSampVerif.HNTest
