import Theorems.Lem_QSampVerif_ProtocolNativeTargetCutDensity
import Theorems.Lem_QSampVerif_ProtocolNativePristineTargetCuts
import Theorems.Lem_QSampVerif_ProtocolNativeGroupedConjugation
import Theorems.Lem_QSampVerif_NativeQPIPSecretAverage

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped Classical Matrix

/-- The original continuation reads a single output after both earlier guards. -/
noncomputable def protocolNativeTargetCutOutput {O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (start : ℕ) (history : Transcript) (decode : Str → Option O) :
    Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ) where
  toFun ρ o := (protocolNativeWeightedTargetCuts front prior V P lam C tape start history
    decode (fun i => if i = o then 1 else 0) * ρ).trace
  map_add' ρ σ := by ext o; simp only [Pi.add_apply, Matrix.mul_add, Matrix.trace_add]
  map_smul' z ρ := by ext o; simp only [Pi.smul_apply, Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply]

theorem protocolNativeTargetCutOutput_apply {O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (start : ℕ) (history : Transcript) (decode : Str → Option O)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (o : O) :
    let x := commonInput lam C
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let output (tr : Transcript) := (V.output (V.view x tape tr)).bind decode
    protocolNativeTargetCutOutput front prior V P lam C tape start history decode ρ o =
      ∑ path : ProtocolNativeTargetCutPath front prior P lam C start,
        let row := protocolNativeTargetCutTransfer front prior V P lam C tape start history ρ path
        nativeAcceptedOutput P next output (prior.rounds x) (targetReadRounds lam C).length row.1 row.2 o := by
  intro x next output
  change (protocolNativeWeightedTargetCuts front prior V P lam C tape start history decode
      (fun i => if i = o then 1 else 0) * ρ).trace = _
  rw [protocolNativeTargetCutTransfer_weighted]
  apply Finset.sum_congr rfl
  intro path _
  simp only [x, next, output, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem protocolNativeTargetCutOutput_weighted {O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (start : ℕ) (history : Transcript) (decode : Str → Option O)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (weight : O → ℝ) :
    (protocolNativeWeightedTargetCuts front prior V P lam C tape start history decode weight * ρ).trace =
      ∑ o, (weight o : ℂ) * protocolNativeTargetCutOutput front prior V P lam C tape start history decode ρ o := by
  simp only [protocolNativeTargetCutOutput_apply, Finset.mul_sum]
  rw [protocolNativeTargetCutTransfer_weighted, Finset.sum_comm]

/-- Changing the majority orientation conjugates the entire signed
output on the original transcript, including both literal guards. -/
theorem protocolNativeTargetCutOutput_conjugated {O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (start : ℕ) (history : Transcript) (decode : Str → Option O)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (o : O) :
    let x := commonInput lam C
    history.length = start → start ≤ front.rounds x → front.rounds x ≤ prior.rounds x →
    V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (front.output (front.view x tape (τ.take (front.rounds x)))).isSome = true) →
    (∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (prior.output (prior.view x tape (τ.take (prior.rounds x)))).isSome = true) →
    protocolNativeTargetCutOutput front prior V P.conjugated lam C tape start history decode (ρ.map star) o =
      star (protocolNativeTargetCutOutput front prior V P lam C tape start history decode ρ o) := by
  intro x hHistory hStart hTime hClock hFront hPrior
  let weight (i : O) : ℝ := if i = o then 1 else 0
  have hCut (Q : Prover) := protocolNativeWeightedTargetCuts_eq_literal front prior V Q lam C tape start history decode
    weight hHistory hStart hTime hClock hFront hPrior
  change (protocolNativeWeightedTargetCuts front prior V P.conjugated lam C tape start history decode weight * ρ.map star).trace =
    star (protocolNativeWeightedTargetCuts front prior V P lam C tape start history decode weight * ρ).trace
  rw [← hCut P.conjugated, ← hCut P, nativeAcceptedWeightedEffect_conjugated, ← nativeMatrix_mapStar_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.map_apply]
  exact (map_sum (starRingEnd ℂ) _ Finset.univ).symm

/-- Read the original grouped source log through the very same linear
continuation. An unrealizable log contributes zero to every word. -/
theorem protocolGroupedSourceEffect_targetCutOutput {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (lam : ℕ) (C : TargetCircuit) (base : Str)
    (decode : Str → Option O) (weight : O → ℝ) (log : RSPAttemptLog)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length base
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let later := base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
    front.rounds x ≤ prior.rounds x → V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true) →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    (protocolGroupedSourceEffect S p V x P decode weight later log * ρ).trace =
      if h : ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w then
        let w := h.choose
        ∑ o, (weight o : ℂ) * protocolNativeTargetCutOutput front prior V P lam C w.1 (2*N) w.2 decode ρ o
      else 0 := by
  intro x plans p N later hTime hClock hFrontGuard hPriorGuard
  rw [protocolGroupedSourceEffect_weightedTargetCuts (prior := prior) hFront hSuffix P lam C base decode weight
    log hTime hClock hFrontGuard hPriorGuard]
  split
  · exact protocolNativeTargetCutOutput_weighted front prior V P lam C _ _ _ decode ρ weight
  · rw [Matrix.zero_mul, Matrix.trace_zero]

/-- The copy states follow the secret tape. Each private record is
traced with the same placement and history on both ciphertext arms. -/
noncomputable def protocolNativeTargetCutTensorAverage {Θ E O A B : Type*}
    [Fintype Θ] [Fintype E] [Fintype O] [DecidableEq O] [Fintype A] [Fintype B]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (weight : Θ → ℝ) (tape : Θ → E → Str) (start : ℕ) (history : Θ → E → Transcript)
    (decode : Str → Option O) (fuse : Θ → E → Matrix (Qubits P.n) (A × B) ℂ) :
    (Θ → Matrix A A ℂ) →ₗ[ℂ] Matrix B B ℂ →ₗ[ℂ] (O → ℂ) where
  toFun copy := ∑ θ, (weight θ : ℂ) • ∑ e,
    (protocolNativeTargetCutOutput front prior V P lam C (tape θ e) start (history θ e) decode).comp
      (nativeTensorDensityBilinear (fuse θ e) (copy θ))
  map_add' copy other := by
    simp only [Pi.add_apply, map_add, LinearMap.comp_add, smul_add, Finset.sum_add_distrib]
  map_smul' z copy := by
    simp only [Pi.smul_apply, map_smul, LinearMap.comp_smul, RingHom.id_apply, ← Finset.smul_sum]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [smul_smul, smul_smul, mul_comm]

theorem protocolNativeTargetCutTensorAverage_apply {Θ E O A B : Type*}
    [Fintype Θ] [Fintype E] [Fintype O] [DecidableEq O] [Fintype A] [Fintype B]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (weight : Θ → ℝ) (tape : Θ → E → Str) (start : ℕ) (history : Θ → E → Transcript)
    (decode : Str → Option O) (fuse : Θ → E → Matrix (Qubits P.n) (A × B) ℂ)
    (copy : Θ → Matrix A A ℂ) (cipher : Matrix B B ℂ) :
    protocolNativeTargetCutTensorAverage front prior V P lam C weight tape start history decode fuse copy cipher =
      ∑ θ, (weight θ : ℂ) • ∑ e,
        protocolNativeTargetCutOutput front prior V P lam C (tape θ e) start (history θ e) decode
          (nativeTensorDensity (fuse θ e) (copy θ) cipher) := by
  simp only [protocolNativeTargetCutTensorAverage, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, nativeTensorDensityBilinear_apply]

/-- The same guarded linear continuation applies to both source arms and
to each positive term of their copy and ciphertext polarizations. -/
theorem protocolNativeTargetCutTensorAverage_cross_le {Θ E O I A B : Type*}
    [Fintype Θ] [Fintype E] [Fintype O] [DecidableEq O] [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {R : I → Type*} [∀ i, Fintype (R i)]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (weight : Θ → ℝ) (tape : Θ → E → Str) (start : ℕ) (history : Θ → E → Transcript)
    (decode : Str → Option O) (fuse : Θ → E → Matrix (Qubits P.n) ((∀ i, R i) × B) ℂ)
    (S U : Finset I) (d J M distance : ℕ) (h : ℝ) (hS : S.card ≤ d) (hU : U.card ≤ d)
    (a b : Θ → ∀ i, EuclideanSpace ℂ (R i)) (ha : ∀ θ i, ‖a θ i‖ ≤ 1) (hb : ∀ θ i, ‖b θ i‖ ≤ 1)
    (hAgree : ∀ θ i, i ∉ S ∪ U → a θ i = b θ i) (F X : Matrix A A ℂ) (K L : Matrix B A ℂ)
    (target : O → ℂ) :
    let T := protocolNativeTargetCutTensorAverage front prior V P lam C weight tape start history decode fuse
    let ε := nativeFactorizableError J M distance h
    (∀ u : Θ → ∀ i, EuclideanSpace ℂ (R i), (∀ θ i, ‖u θ i‖ ≤ 1) →
      (∀ θ i, i ∉ S ∪ U → u θ i = a θ i) → ∀ N : Matrix B A ℂ,
      acceptedL1 (centerAccepted target (T (fun θ => copywiseOuterProduct (u θ) (u θ)) (N * (Fᴴ * X * F) * Nᴴ))) ≤
        2 * ε * refMass (Fᴴ * F) N) →
    acceptedL1 (centerAccepted target (T (fun θ => copywiseOuterProduct (a θ) (b θ)) (K * (Fᴴ * X * F) * Lᴴ))) ≤
      4 * 16 ^ d * ε * Real.sqrt (refMass (Fᴴ * F) K * refMass (Fᴴ * F) L) := by
  intro T ε hPositive
  exact acceptedPreparationCross_varyingSecrets_le S U d hS hU a b ha hb hAgree F X K L target T ε
    (nativeFactorizableError_nonneg J M distance h) hPositive

end QSampVerif.HNTest.NativeMeasurement
