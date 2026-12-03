import Theorems.Lem_QSampVerif_HNNativePhysicalFailure

set_option autoImplicit false
set_option maxRecDepth 4500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

/-- The Kraus operator for one literal first-response record, with the
public-report projection and the two fresh coin factors included. -/
noncomputable def compiledFirstOperator {n : ℕ} (S : QFHEScheme) (κ L width : ℕ)
    (first : RoundStep n) (q : Str) (r : CompiledCHSHRecord S κ L width first.outW.length) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  let keys := S.gen κ L (List.ofFn r.1)
  let ct := S.enc κ keys.1 q (List.ofFn r.2.1)
  let c := ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ width)⁻¹
  let D := Matrix.diagonal (fun x : Qubits n =>
    if ∀ j : Fin first.outW.length, x (first.outW.get j) = r.2.2 j then (1 : ℂ) else 0)
  (Real.sqrt c : ℂ) • (D * first.responseMatrix (tup [keys.2, ct]))

theorem compiledFirstOperator_mulVec {n : ℕ} (S : QFHEScheme) (κ L width : ℕ)
    (first : RoundStep n) (q : Str) (r : CompiledCHSHRecord S κ L width first.outW.length) (ψ : QState n) :
    compiledFirstOperator S κ L width first q r *ᵥ ψ = compiledCHSHFirstState S κ L width first q ψ r := by
  rcases r with ⟨g, e, a⟩
  simp only [compiledFirstOperator, compiledCHSHFirstState, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    RoundStep.responseMatrix_mulVec]
  congr 1
  funext x
  simp only [Matrix.mulVec_diagonal, project]
  split <;> simp

/-- Expectation on an unnormalized input, evaluated directly on amplitudes. -/
noncomputable def sourceEffectValue {n : ℕ} (E : Matrix (Qubits n) (Qubits n) ℂ) (ψ : QState n) : ℝ :=
  (E * Matrix.vecMulVec ψ (star ψ)).trace.re

theorem sourceEffectValue_quadratic {n : ℕ} (E : Matrix (Qubits n) (Qubits n) ℂ) (ψ : QState n) :
    sourceEffectValue E ψ = (∑ x, star (ψ x) * (E *ᵥ ψ) x).re := by
  simp only [sourceEffectValue, Matrix.mul_vecMulVec, Matrix.trace, Matrix.diag_apply,
    Matrix.vecMulVec_apply, Pi.star_apply]
  apply congrArg Complex.re
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

private theorem sourceEffectValue_sum {n : ℕ} {I : Type*} [Fintype I]
    (E : I → Matrix (Qubits n) (Qubits n) ℂ) (ψ : QState n) :
    sourceEffectValue (∑ i, E i) ψ = ∑ i, sourceEffectValue (E i) ψ := by
  simp only [sourceEffectValue, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]

private theorem sourceEffectValue_realSmul {n : ℕ}
    (c : ℝ) (E : Matrix (Qubits n) (Qubits n) ℂ) (ψ : QState n) :
    sourceEffectValue ((c : ℂ) • E) ψ = c * sourceEffectValue E ψ := by
  simp [sourceEffectValue, Matrix.trace_smul, Complex.mul_re]

private theorem firstEffect_composed {n : ℕ} (E K : Matrix (Qubits n) (Qubits n) ℂ) (ψ : QState n) :
    sourceEffectValue (Kᴴ * E * K) ψ = sourceEffectValue E (K *ᵥ ψ) := by
  let ρ := Matrix.vecMulVec ψ (star ψ)
  unfold sourceEffectValue
  apply congrArg Complex.re
  change (Kᴴ * E * K * ρ).trace = _
  rw [show Kᴴ * E * K * ρ = Kᴴ * (E * K * ρ) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm, show E * K * ρ * Kᴴ = E * (K * ρ * Kᴴ) by simp only [Matrix.mul_assoc]]
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

private noncomputable def trialEffect {n : ℕ} (T : Trial 9) (S : QFHEScheme) (κ L width : ℕ)
    (first B : RoundStep n) (decode : RSPFirstDecoder) : Matrix (Qubits n) (Qubits n) ℂ :=
  let q := T.first.fixedCode width
  ∑ r : CompiledCHSHRecord S κ L q.length first.outW.length,
    let K := compiledFirstOperator S κ L q.length first q r
    let label := decodedLabel S κ L q.length r q decode
    Kᴴ * B.responseEffect T.second.code (T.acceptsReport label) * K

private theorem trialEffect_value {n : ℕ} (T : Trial 9) (S : QFHEScheme) (κ L width : ℕ)
    (first B : RoundStep n) (decode : RSPFirstDecoder) (ψ : QState n) :
    sourceEffectValue (trialEffect T S κ L width first B decode) ψ = (T.questionSet width decode).testScore S κ L first B ψ := by
  rw [fixedTrial_score_records]
  simp only [trialEffect, sourceEffectValue_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [firstEffect_composed, compiledFirstOperator_mulVec]
  exact B.responseEffect_trace _ _ _

/-- An ordinary finite effect for the actual native sampled win
probability, including the bounded dyadic input question sampler. -/
noncomputable def sampledSourceWinEffect {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (decode : RSPFirstDecoder) : Matrix (Qubits n) (Qubits n) ℂ :=
  (Complex.ofReal (((2 : ℝ) ^ bits)⁻¹)) •
    ∑ r : Qubits bits, trialEffect (sourceTrial (sampleSourceCoins bits r)) S κ L (Question.frameWidth 9) first B decode

theorem sampledSourceWinEffect_value {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (decode : RSPFirstDecoder) (ψ : QState n) :
    sourceEffectValue (sampledSourceWinEffect S κ L bits first B decode) ψ =
      sampledCliffordScore S κ L bits first B ψ decode := by
  simp only [sampledSourceWinEffect, sampledCliffordScore, sourceEffectValue_realSmul,
    sourceEffectValue_sum, trialEffect_value]

theorem sampledSourceWinEffect_bounds {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (decode : RSPFirstDecoder) (ψ : QState n) :
    0 ≤ sourceEffectValue (sampledSourceWinEffect S κ L bits first B decode) ψ ∧
      sourceEffectValue (sampledSourceWinEffect S κ L bits first B decode) ψ ≤ bornWeight ψ := by
  rw [sampledSourceWinEffect_value]
  unfold sampledCliffordScore
  have hTerm (u : Qubits bits) :=
    ((sourceTrial (sampleSourceCoins bits u)).questionSet (Question.frameWidth 9) decode).testScore_bounds
      S κ L first B ψ
  have hWeight : 0 ≤ ((2 : ℝ) ^ bits)⁻¹ := by positivity
  refine ⟨mul_nonneg hWeight (Finset.sum_nonneg fun u _ => (hTerm u).1), ?_⟩
  calc
    _ ≤ ((2 : ℝ) ^ bits)⁻¹ * ∑ _u : Qubits bits, bornWeight ψ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => (hTerm u).2) hWeight
    _ = _ := by simp [Qubits, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow]

local instance (k : ℕ) (A : Type*) [DecidableEq A] : DecidableEq (ChartWord k × A) :=
  inferInstanceAs (DecidableEq ((Fin k → ZMod 2) × A))

private noncomputable def keptBadKraus {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (decode : RSPFirstDecoder) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (r : CompiledCHSHRecord S κ L (Question.frameWidth 9) first.outW.length) :
    Matrix (ChartOutput 9 (MinusBasis 9 (Qubits n))) (Qubits n) ℂ :=
  let ℓ := Question.frameWidth 9
  let q := (preparationQuestion 9 axes).fixedCode ℓ
  let lab := decodedLabel S κ L ℓ r q decode
  sourceExtractionComplement axes (preparationBits lab) (ChartWord 9 × MinusBasis 9 (Qubits n)) *
    sourcePreparationIsometry B anchor * compiledFirstOperator S κ L ℓ first q r

/-- The ordinary finite effect that records the physical bad marker on
a kept attempt, after sampling the fresh key and encryption coins. -/
noncomputable def physicalSourceBadEffect {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (decode : RSPFirstDecoder) (anchor : Fin 9) (axes : Fin 9 → Axis) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  ∑ r : CompiledCHSHRecord S κ L (Question.frameWidth 9) first.outW.length,
    let K := keptBadKraus S κ L first B decode anchor axes r
    Kᴴ * K

private theorem sourceEffectValue_gram {n : ℕ} {A : Type*} [Fintype A]
    (K : Matrix A (Qubits n) ℂ) (ψ : QState n) :
    sourceEffectValue (Kᴴ * K) ψ = bornWeight (K *ᵥ ψ) := by
  unfold sourceEffectValue
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm Kᴴ, ← refMass, refMass_ket]
  rfl

theorem physicalSourceBadEffect_value {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (decode : RSPFirstDecoder) (anchor : Fin 9) (axes : Fin 9 → Axis) (ψ : QState n) :
    sourceEffectValue (physicalSourceBadEffect S κ L first B decode anchor axes) ψ =
      physicalSourceFailure S κ L first B ψ decode anchor axes := by
  rw [physicalSourceFailure_eq]
  simp only [physicalSourceBadEffect, sourceEffectValue_sum, sourceEffectValue_gram, sourceAttemptFailure,
    sourceExtractionBranchFailure_bornWeight, keptBadKraus, ← Matrix.mulVec_mulVec, compiledFirstOperator_mulVec]

theorem physicalSourceBadEffect_bounds {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (decode : RSPFirstDecoder) (anchor : Fin 9) (axes : Fin 9 → Axis) (ψ : QState n) :
    0 ≤ sourceEffectValue (physicalSourceBadEffect S κ L first B decode anchor axes) ψ ∧
      sourceEffectValue (physicalSourceBadEffect S κ L first B decode anchor axes) ψ ≤ bornWeight ψ := by
  rw [physicalSourceBadEffect_value]
  unfold physicalSourceFailure
  constructor
  · exact Finset.sum_nonneg fun _ _ => by unfold bornWeight; positivity
  · let ℓ := Question.frameWidth 9
    let q := (preparationQuestion 9 axes).fixedCode ℓ
    let input := compiledCHSHFirstState S κ L ℓ first q ψ
    let lab (r : CompiledCHSHRecord S κ L ℓ first.outW.length) := decodedLabel S κ L ℓ r q decode
    have hTerm (r : CompiledCHSHRecord S κ L ℓ first.outW.length) :
        bornWeight (physicalBadAmplitude axes (lab r) (sourceSignedDilation B anchor *ᵥ input r)) ≤
          bornWeight (input r) := by
      unfold physicalBadAmplitude
      let u := sourceSignedDilation B anchor *ᵥ input r
      let z := retainedSignedDataChart n u
      let c := defectCircuit (retainedDefectLayout n (preparationBits (lab r))) axes
      calc
        _ ≤ bornWeight (runLayered c z) := by
          unfold bornWeight
          apply Finset.sum_le_sum
          intro x _
          by_cases h : x (retainedDefectWire n) = true <;> simp [h, c, z, u]
        _ = bornWeight z := runLayered_preserves_born_weight c z
        _ = bornWeight u := retainedSignedDataChart_bornWeight u
        _ = _ := bornWeight_isometry _ (sourceSignedDilation_isometry B anchor) _
    exact (Finset.sum_le_sum fun r _ => hTerm r).trans_eq (compiledCHSHFirstState_sum S κ L ℓ first q ψ)

end QSampVerif.HNTest.NativeLabel
