import Theorems.Lem_QSampVerif_HNDephasingEstimate
import Theorems.Lem_QSampVerif_HNLinearRigidity
import Theorems.Lem_QSampVerif_ExtendedPauliTagCodec

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

abbrev sourceDephasingOrder : Fin 3 → Fin 3 := ![0, 2, 1]

def sourceDephasingAxis (i : Fin 3) : Axis := sourceAxes false (sourceDephasingOrder i)

/-- The ordinary central conjugation flag in the exact signed representation. -/
noncomputable def sourceConjugationFlag {A : Type*} [Fintype A] [DecidableEq A] :
    Matrix (MinusBasis 9 A) (MinusBasis 9 A) ℂ :=
  (-Complex.I) • minusSectorAction (central 9 1)

private theorem minusAction_norm (A : Type*) [Fintype A] [DecidableEq A]
    (g : ExtendedPauli 9) (v : MinusBasis 9 A → ℂ) :
    bornWeight (minusSectorAction g *ᵥ v) = bornWeight v := by
  let U : Matrix (MinusBasis 9 A) _ ℂ := minusSectorAction g
  have hIso : Uᴴ * U = 1 := by
    calc
      _ = minusSectorAction (g⁻¹ * g) := by
        change (minusSectorAction (A := A) g)ᴴ * _ = _
        rw [minusSectorAction_adjoint]
        exact (minusSectorAction_mul (A := A) g⁻¹ g).symm
      _ = _ := by rw [inv_mul_cancel, minusSectorAction_one]
  exact bornWeight_isometry U hIso v

private theorem sourceConjugationFlag_norm (A : Type*) [Fintype A] [DecidableEq A]
    (v : MinusBasis 9 A → ℂ) : bornWeight (sourceConjugationFlag *ᵥ v) = bornWeight v := by
  unfold sourceConjugationFlag
  rw [Matrix.smul_mulVec]
  have hUnit : ‖-Complex.I‖ = 1 := by simp
  simp only [bornWeight, Pi.smul_apply, smul_eq_mul, norm_mul, hUnit, one_mul]
  exact minusAction_norm A (central 9 1) v

private theorem coordinateMask_weight (j : Fin 9) : hammingWeight (coordinateMask j) = 1 := by
  unfold hammingWeight
  have h : (Finset.univ.filter fun i => coordinateMask j i = true) = {j} := by
    ext i
    simp [coordinateMask]
  rw [h, Finset.card_singleton]

private theorem coordinateY_factor (j : Fin 9) :
    yWord (coordinateMask j) = central 9 1 * xWord (coordinateMask j) * zWord (coordinateMask j) := by
  rw [mul_assoc, central_left_coords]
  apply ExtendedPauli.ext
  · simp [yWord, coordinateMask_weight, xWord, zWord, ExtendedPauliLetter.phaseTwist]
  · funext i
    simp [yWord, xWord, zWord, ExtendedPauliLetter.product]

private theorem sourceConjugationFlag_product (A : Type*) [Fintype A] [DecidableEq A] (j : Fin 9)
    (v : MinusBasis 9 A → ℂ) :
    sourceConjugationFlag *ᵥ
      (minusSectorAction (pauliAxisWord X (coordinateMask j)) *ᵥ
        (minusSectorAction (pauliAxisWord Z (coordinateMask j)) *ᵥ v)) =
      (-Complex.I) • (minusSectorAction (pauliAxisWord Y (coordinateMask j)) *ᵥ v) := by
  change ((-Complex.I) • minusSectorAction (central 9 1)) *ᵥ
      (minusSectorAction (xWord (coordinateMask j)) *ᵥ (minusSectorAction (zWord (coordinateMask j)) *ᵥ v)) =
    (-Complex.I) • (minusSectorAction (yWord (coordinateMask j)) *ᵥ v)
  rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  apply congrArg (fun T : Matrix (MinusBasis 9 A) _ ℂ => (-Complex.I) • (T *ᵥ v))
  calc
    _ = minusSectorAction (A := A) (central 9 1 * xWord (coordinateMask j)) *
        minusSectorAction (zWord (coordinateMask j)) :=
      congrArg (fun T : Matrix (MinusBasis 9 A) _ ℂ => T * minusSectorAction (zWord (coordinateMask j)))
        (minusSectorAction_mul (A := A) _ _).symm
    _ = minusSectorAction (A := A) (central 9 1 * xWord (coordinateMask j) * zWord (coordinateMask j)) :=
      (minusSectorAction_mul (A := A) _ _).symm
    _ = _ := congrArg (minusSectorAction (A := A)) (coordinateY_factor j).symm

private noncomputable abbrev sourceEnsemble {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (prep : Layered n) (q : Question 9) :=
  compiledCHSHFirstState S κ L (Question.frameWidth 9) first
    (q.fixedCode (Question.frameWidth 9)) (runLayered prep (zeroState n))

/-- Acceptance of a detector on the literal source ensemble, with all first
report, key-generation and encryption randomness summed out. -/
noncomputable def sourceDetectorValue {n : ℕ} {C : Type*} [Fintype C]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (prep : Layered n)
    (M : QState n →ₗ[ℂ] (C → ℂ)) (q : Question 9) : ℝ :=
  dephasingEnsembleWeight fun r => M (sourceEnsemble S κ L first prep q r)

def SourceDetectorHiding {n : ℕ} {C : Type*} [Fintype C]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (prep : Layered n)
    (M : QState n →ₗ[ℂ] (C → ℂ)) (η : ℝ) : Prop :=
  ∀ q p : Question 9, q.jointSize ≤ 3 → p.jointSize ≤ 3 →
    |sourceDetectorValue S κ L first prep M q - sourceDetectorValue S κ L first prep M p| ≤ η

private theorem sourceEnsemble_weight {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (prep : Layered n) (q : Question 9) : dephasingEnsembleWeight (sourceEnsemble S κ L first prep q) = 1 := by
  unfold dephasingEnsembleWeight
  rw [compiledCHSHFirstState_sum]
  exact (runLayered_preserves_born_weight prep (zeroState n)).trans (bornWeight_zeroState n)

private theorem sourceParity_detector_insert_of_score {n : ℕ} {C : Type*} [Fintype C]
    (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n) (prep : Layered n)
    (decode : RSPFirstDecoder) (ε η ηDet : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3) (i : Fin 3) (a : Qubits 9)
    (M : QState n →ₗ[ℂ] (C → ℂ)) (hM : ∀ u, bornWeight (M u) ≤ bornWeight u)
    (hHide : SourceDetectorHiding S κ L first prep M ηDet)
    (hHideU : SourceDetectorHiding S κ L first prep
      (M.comp (pauliBasisMatrix B (sourceAxes false i) a).mulVecLin) ηDet) :
    |sourceDetectorValue S κ L first prep M q - sourceDetectorValue S κ L first prep
      (M.comp (pauliBasisMatrix B (sourceAxes false i) a).mulVecLin) q| ≤
      4 * Real.sqrt (sourceLocalLoss bits ε η) + 2 * ηDet := by
  let W := sourceAxes false i
  let Q : Question 9 := .basis (.pure W)
  let T := wrapConsistency (smallLarge (.pure W) a) true true
  let ℓ := Question.frameWidth 9
  let ψ := runLayered prep (zeroState n)
  let δ := sourceLocalLoss bits ε η
  let U := pauliBasisMatrix B W a
  let φ := sourceEnsemble S κ L first prep Q
  have hQ : Q.jointSize ≤ 3 := by change 0 ≤ 3; decide
  have hLoss : bornWeight ψ - (T.questionSet ℓ decode).testScore S κ L first B ψ ≤ δ := by
    apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
    obtain ⟨coins, hItem, hTrial⟩ :=
      sourceTrial_smallLarge (sampleSourceCoins 0 (fun j => j.elim0)) false i a true true
    exact ⟨coins, by rw [hItem]; decide, hTrial⟩
  let expected (record : CompiledCHSHRecord S κ L ℓ first.outW.length) :=
    dotBits (fun j => (decodedLabel S κ L ℓ record (Q.fixedCode ℓ) decode).getD j.val false) a
  have hm := (pureParity_marginal_loss S κ L first B prep decode W a hOut).trans hLoss
  have hDefect : dephasingEnsembleWeight (fun r => U *ᵥ φ r - answerSign (expected r) • φ r) ≤ 4 * δ := by
    unfold dephasingEnsembleWeight
    have hPt (r : CompiledCHSHRecord S κ L ℓ first.outW.length) :
        bornWeight (U *ᵥ φ r - answerSign (expected r) • φ r) =
          4 * bornWeight ((1 - B.responseEffect Q.code
            (fun z => decide (parityReport ((reportMask (w := B.outW.length) a).map Fin.val) z = expected r))) *ᵥ φ r) :=
      B.responseSign_bit_branch_defect _ _ _ _
    simp only [hPt, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hm (by norm_num)
  exact detector_insert_via_matched_question (sourceEnsemble S κ L first prep q) φ U.mulVecLin M
    (fun r => answerSign (expected r)) (fun r => by unfold answerSign; split <;> simp)
    (bornWeight_isometry U (pauliBasisMatrix_isometry B W a)) hM
    (sourceEnsemble_weight S κ L first prep Q).le δ ηDet hDefect (hHide q Q hFit hQ) (hHideU q Q hFit hQ)

/-- The three input effects whose ciphertext hiding certifies dephasing
for one uniformly chosen detector on the signed source space. -/
noncomputable def dephasingInputDetectors {n : ℕ} {C : Type*} (B : RoundStep n) (anchor j : Fin 9)
    (M : (MinusBasis 9 (Qubits n) → ℂ) →ₗ[ℂ] (C → ℂ)) : Fin 3 → QState n →ₗ[ℂ] (C → ℂ) :=
  let V := (sourceSignedDilation B anchor).mulVecLin
  let F : (MinusBasis 9 (Qubits n) → ℂ) →ₗ[ℂ] (MinusBasis 9 (Qubits n) → ℂ) :=
    (sourceConjugationFlag (A := Qubits n)).mulVecLin
  let P := (minusSectorAction (A := Qubits n) (pauliAxisWord X (coordinateMask j))).mulVecLin
  ![((M.comp F).comp V), (((M.comp F).comp P).comp V), M.comp V]

/-- Quantitative dephasing of the same signed source ensemble as the
rigidity theorem, with explicit effects for the six CPA comparisons. -/
theorem sourceSignedDephasing_of_score {n : ℕ} {C : Type*} [Fintype C]
    (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n) (prep : Layered n)
    (decode : RSPFirstDecoder) (ε η ηDet : ℝ) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (anchor j : Fin 9) (M : (MinusBasis 9 (Qubits n) → ℂ) →ₗ[ℂ] (C → ℂ))
    (hM : ∀ u, bornWeight (M u) ≤ bornWeight u)
    (hDetector : ∀ i, SourceDetectorHiding S κ L first prep (dephasingInputDetectors B anchor j M i) ηDet ∧
      SourceDetectorHiding S κ L first prep ((dephasingInputDetectors B anchor j M i).comp
        (pauliBasisMatrix B (sourceDephasingAxis i) (coordinateMask j)).mulVecLin) ηDet) :
    let D := dephasingInputDetectors B anchor j M
    |sourceDetectorValue S κ L first prep (D 0) q - sourceDetectorValue S κ L first prep (D 2) q| ≤
      3 * (4 * Real.sqrt (sourceLocalLoss bits ε η) + 2 * ηDet +
        2 * Real.sqrt (10 * parityWordLoss bits ε η 1)) := by
  let φ := sourceEnsemble S κ L first prep q
  let a := coordinateMask j
  let V := (sourceSignedDilation B anchor).mulVecLin
  let F : (MinusBasis 9 (Qubits n) → ℂ) →ₗ[ℂ] (MinusBasis 9 (Qubits n) → ℂ) :=
    (sourceConjugationFlag (A := Qubits n)).mulVecLin
  let P (i : Fin 3) := (minusSectorAction (A := Qubits n) (pauliAxisWord (sourceDephasingAxis i) a)).mulVecLin
  let U (i : Fin 3) := (pauliBasisMatrix B (sourceDephasingAxis i) a).mulVecLin
  let D := dephasingInputDetectors B anchor j M
  let δ := 10 * parityWordLoss bits ε η 1
  let τ := 4 * Real.sqrt (sourceLocalLoss bits ε η) + 2 * ηDet
  have hV : ∀ u, bornWeight (V u) = bornWeight u :=
    bornWeight_isometry _ (sourceSignedDilation_isometry B anchor)
  have hF (u : MinusBasis 9 (Qubits n) → ℂ) : bornWeight (F u) = bornWeight u := by
    simpa only [F, Matrix.mulVecLin_apply] using sourceConjugationFlag_norm (Qubits n) u
  have hU (i) : ∀ u, bornWeight (U i u) = bornWeight u :=
    bornWeight_isometry _ (pauliBasisMatrix_isometry B (sourceDephasingAxis i) a)
  have hP (i : Fin 3) (u : MinusBasis 9 (Qubits n) → ℂ) : bornWeight (P i u) = bornWeight u := by
    simpa only [P, Matrix.mulVecLin_apply] using minusAction_norm (Qubits n) (pauliAxisWord (sourceDephasingAxis i) a) u
  have hDefect (i) : dephasingEnsembleWeight (fun r => V (U i (φ r)) - P i (V (φ r))) ≤ δ := by
    let t : TestedParity := (false, sourceDephasingOrder i, a)
    have hRig := testedParityWord_rigidity_of_score S κ L bits first B prep decode ε η hε hη
      hChsh hScore hHide hComb wire hOut q hFit anchor [t] (by change 1 ≤ 5; decide)
    dsimp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, zero_add] at hRig
    simp only [largeParityProduct, testedParityGroupProduct, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] at hRig
    rw [sourceQuestionDensity_mass] at hRig
    simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec] at hRig
    exact hRig
  have hContract (i : Fin 3) (u : QState n) : bornWeight (D i u) ≤ bornWeight u := by
    fin_cases i
    · exact (hM _).trans (by exact Eq.le ((hF _).trans (hV _)))
    · exact (hM _).trans (by exact Eq.le ((hF _).trans ((hP 0 _).trans (hV _))))
    · exact (hM _).trans (hV _).le
  have hStep (i : Fin 3) :=
    sourceParity_detector_insert_of_score S κ L bits first B prep decode ε η ηDet hChsh hScore hOut q hFit
      (sourceDephasingOrder i) a (D i) (hContract i) (hDetector i).1 (hDetector i).2
  have hProd (u : MinusBasis 9 (Qubits n) → ℂ) : F (P 0 (P 1 u)) = (-Complex.I) • P 2 u := by
    simp only [F, P, Matrix.mulVecLin_apply]
    exact sourceConjugationFlag_product (Qubits n) j u
  have hY := hStep 2
  rw [abs_sub_comm] at hY
  have hBound := flag_dephasing_six_steps φ V U P F M hV hU hP hF hM (-Complex.I) (by simp) hProd
    (fun _ => τ) (fun _ => δ) hDefect (hStep 0) (hStep 1) hY
  rw [sourceEnsemble_weight] at hBound
  simp only [Real.sqrt_one, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hBound
  exact hBound

end QSampVerif.HNTest
