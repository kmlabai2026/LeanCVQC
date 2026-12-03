import Theorems.Lem_QSampVerif_HNWeightedRigiditySwitch
import Theorems.Lem_QSampVerif_HNBellRepresentedSigns

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

abbrev EdgeSignTerm := Option (Bool × Bool)

noncomputable def edgeSignCoefficient : EdgeSignTerm → ℝ
  | none => 1 / 2
  | some _ => -1 / 4

def edgeSignFactors (i j : Fin 9) : EdgeSignTerm → List TestedParity
  | none => []
  | some (a, b) =>
    [(false, if a then 1 else 0, coordinateMask i), (true, 2, coordinateMask i),
      (false, if b then 1 else 0, coordinateMask j), (true, 2, coordinateMask j)]

noncomputable def edgeSignReference {A : Type*} [Fintype A] [DecidableEq A] (i j : Fin 9) :
    Matrix (MinusBasis 9 A) (MinusBasis 9 A) ℂ :=
  ∑ t, (edgeSignCoefficient t : ℂ) • minusSectorAction (testedParityGroupProduct (edgeSignFactors i j t))

private theorem edgeSignCoordinateWord (i : Fin 9) (useY : Bool) :
    testedParityWord (false, if useY then 1 else 0, coordinateMask i) *
      testedParityWord (true, 2, coordinateMask i) = axisSignChoice i useY := by
  cases useY
  · rfl
  · change yWord (coordinateMask i) * gWord (coordinateMask i) =
      (central 9 1 * (xWord (coordinateMask i) * zWord (coordinateMask i))) * gWord (coordinateMask i)
    congr 1
    have hw : hammingWeight (coordinateMask i) = 1 := by
      unfold hammingWeight
      have h : (Finset.univ.filter fun k => coordinateMask i k = true) = {i} := by
        ext k
        simp [coordinateMask]
      rw [h, Finset.card_singleton]
    apply ExtendedPauli.ext
    · simp [yWord, hw, ExtendedPauli.mul_phase, central, xWord, zWord, ExtendedPauliLetter.phaseTwist,
        ExtendedPauliLetter.identity]
    · funext k
      simp [yWord, central, xWord, zWord, ExtendedPauliLetter.product, ExtendedPauliLetter.identity]

private theorem edgeSignFactors_word (i j : Fin 9) (a b : Bool) :
    testedParityGroupProduct (edgeSignFactors i j (some (a, b))) = axisSignChoice i a * axisSignChoice j b := by
  simp only [testedParityGroupProduct, edgeSignFactors, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← edgeSignCoordinateWord, mul_assoc]

theorem edgeSignReference_eq_groupSum {A : Type*} [Fintype A] [DecidableEq A] (i j : Fin 9) :
    edgeSignReference (A := A) i j =
      (1 / 2 : ℂ) • (1 - (1 / 2 : ℂ) • ∑ a : Bool, ∑ b : Bool,
        minusSectorAction (A := A) (axisSignChoice i a * axisSignChoice j b)) := by
  unfold edgeSignReference
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [edgeSignFactors_word]
  simp only [edgeSignCoefficient, edgeSignFactors, testedParityGroupProduct, List.map_nil,
    List.prod_nil, minusSectorAction_one, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_ofNat, Fintype.sum_bool]
  module

theorem edgeSignFactors_length_le (i j : Fin 9) (t : EdgeSignTerm) : (edgeSignFactors i j t).length ≤ 4 := by
  cases t with
  | none => change 0 ≤ 4; decide
  | some p => rcases p with ⟨a, b⟩; change 4 ≤ 4; decide

private theorem edgeSignCoefficient_abs_le (t : EdgeSignTerm) : |edgeSignCoefficient t| ≤ 1 := by
  cases t <;> norm_num [edgeSignCoefficient]

theorem edgeSignReference_switch_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Bool → Question 9) (hFit : ∀ b, (q b).jointSize ≤ 3)
    (anchor i j : Fin 9) :
    let V := sourceSignedDilation B anchor
    let T := edgeSignReference (A := Qubits n) i j
    refMass (sourceQuestionDensity S κ L first prep (q false)) (T *ₘ V) ≤
      4 * refMass (sourceQuestionDensity S κ L first prep (q true)) (T *ₘ V) +
      1500 * parityWordLoss bits ε η 4 + 100 * η := by
  let I := MinusBasis 9 (Qubits n)
  let c := edgeSignCoefficient
  let V := sourceSignedDilation B anchor
  let parities := edgeSignFactors i j
  let w (t : EdgeSignTerm) := largeParityProductWord B ((parities t).map TestedParity.factor)
  let M (t : EdgeSignTerm) := largeParityProduct B ((parities t).map TestedParity.factor)
  let T (t : EdgeSignTerm) : Matrix I I ℂ := minusSectorAction (testedParityGroupProduct (parities t))
  let C := edgeSignReference (A := Qubits n) i j
  let loss := parityWordLoss bits ε η 4
  have hδ : 0 ≤ sourceLocalLoss bits ε η := by unfold sourceLocalLoss; positivity
  have hTail : 0 ≤ pureRigidityLoss bits ε η + (32 * sourceLocalLoss bits ε η + 12 * η) := by unfold pureRigidityLoss; positivity
  have hWord (t : EdgeSignTerm) : numInstr (w t) ≤ 4 * parityFactorBudget B := by
    have h := largeParityProductWord_numInstr_le B ((parities t).map TestedParity.factor)
    rw [List.length_map] at h
    exact h.trans (Nat.mul_le_mul_right _ (edgeSignFactors_length_le i j t))
  have hCap (p r : EdgeSignTerm) : numInstr (w p) + numInstr (w r) ≤ mixedRigidityGateBudget B := by
    have h₁ := hWord p
    have h₂ := hWord r
    unfold mixedRigidityGateBudget
    omega
  have hTerm (b : Bool) (t : EdgeSignTerm) : refMass (sourceQuestionDensity S κ L first prep (q b))
      (V *ₘ M t - T t *ₘ V) ≤ 10 * loss := by
    have hLen : (parities t).length ≤ 4 := edgeSignFactors_length_le i j t
    have h := testedParityWord_rigidity_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore hHide hComb
      wire hOut (q b) (hFit b) anchor (parities t) (hLen.trans (by decide))
    have hSize : (4 : ℝ)^(parities t).length ≤ (4 : ℝ)^4 := pow_le_pow_right₀ (by norm_num) hLen
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSize hTail) (by norm_num))
  have hTransfer (b : Bool) : refMass (sourceQuestionDensity S κ L first prep (q b))
      (V *ₘ (∑ t, (c t : ℂ) • M t) - C *ₘ V) ≤ 250 * loss := by
    have h := sourceDensity_linearCombination_rigidity_le S κ L first prep (q b) c M T V
      edgeSignCoefficient_abs_le (fun _ => 10 * loss) (hTerm b)
    change refMass (sourceQuestionDensity S κ L first prep (q b)) (V *ₘ (∑ t, (c t : ℂ) • M t) - C *ₘ V) ≤ _ at h
    refine h.trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_option, Fintype.card_prod, Fintype.card_bool]
    norm_num
    ring
  have hCount : (∑ p, ∑ r, |c p * c r|) ≤ 25 := by
    calc
      _ ≤ ∑ _ : EdgeSignTerm, ∑ _ : EdgeSignTerm, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro p _
        apply Finset.sum_le_sum
        intro r _
        rw [abs_mul]
        exact (mul_le_mul (edgeSignCoefficient_abs_le p) (edgeSignCoefficient_abs_le r) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = _ := by simp [Fintype.card_option, Fintype.card_prod, Fintype.card_bool]; norm_num
  have hBound := sourceWeightedRigidity_switch_le S κ L first prep q hFit η (mixedRigidityGateBudget B) hHide c w M
    (fun t z => largeParityProductWord_run B ((parities t).map TestedParity.factor) z) hCap C V
    (sourceSignedDilation_isometry B anchor) (250 * loss) hTransfer
  have h100 := mul_le_mul_of_nonneg_left hCount (by positivity : 0 ≤ 4 * η)
  change refMass (sourceQuestionDensity S κ L first prep (q false)) (C *ₘ V) ≤
    4 * refMass (sourceQuestionDensity S κ L first prep (q true)) (C *ₘ V) + 1500 * loss + 100 * η
  linarith only [hBound, h100]

end QSampVerif.HNTest
