import Theorems.Lem_QSampVerif_NativeAdaptiveResourceCut
import Theorems.Lem_QSampVerif_NativeQPIPWeightedEffect
import Theorems.Lem_QSampVerif_ProtocolTargetSuffixSchedule
import Theorems.Lem_QSampVerif_ProtocolTargetAcceptedExtension

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7600

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- Splice the weighted output effect at an admitted original resource
cut. Each accepted branch retains its original transcript and Kraus map. -/
theorem nativeAcceptedWeightedEffect_resourceCut {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O) (admit : Transcript → Bool)
    (start count remaining : ℕ) (history : Transcript)
    (hReject : ∀ a : Path P start count,
      let t := adaptiveResourceHistory P next start count a history
      admit t = false → ∀ τ, t <+: τ → output τ = none) (weight : O → ℝ) :
    nativeAcceptedWeightedEffect P next output start (count+remaining) history weight =
      ∑ a : Path P start count,
        let t := adaptiveResourceHistory P next start count a history
        let K := adaptivePathKraus P next start count a history
        if admit t then Kᴴ * nativeAcceptedWeightedEffect P next output (start+count) remaining t weight * K else 0 := by
  unfold nativeAcceptedWeightedEffect
  simp only [adaptiveEffect_resourceCut,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  let t := adaptiveResourceHistory P next start count a history
  let K := adaptivePathKraus P next start count a history
  let E (o : O) := adaptiveEffect P next (fun τ => decide (output τ = some o)) (start+count) remaining t
  change (∑ o, (weight o : ℂ) • (Kᴴ * E o * K)) = if admit t then Kᴴ * (∑ o, (weight o : ℂ) • E o) * K else 0
  cases h : admit t with
  | false =>
    have hZero (o : O) : E o = 0 := adaptiveEffect_zero_of_no_extension P next _ (start+count) remaining t (by
      intro τ hPrefix
      rw [hReject a h τ hPrefix]
      rfl)
    simp only [Bool.false_eq_true,if_false,hZero,Matrix.mul_zero,Matrix.zero_mul,smul_zero,Finset.sum_const_zero]
  | true =>
    simp only [if_true,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

end QSampVerif.NativeFixedTranscript

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ TrapCode
open scoped Classical Matrix

/-- The literal accepted-prefix implication removes rejected branches
from the original weighted effect at any verifier clock. -/
theorem protocolNativeAcceptedWeightedEffect_atCut {O : Type*} [Fintype O] [DecidableEq O]
    (V cut : ClassicalVerifier) (P : Prover) (x tape : Str) (decode : Str → Option O) (weight : O → ℝ)
    (start remaining : ℕ) (history : Transcript) (hHistory : history.length = start)
    (hTime : start ≤ cut.rounds x) (hRemaining : V.rounds x = cut.rounds x+remaining)
    (hAccept : ∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (cut.output (cut.view x tape (τ.take (cut.rounds x)))).isSome = true) :
    let next (τ : Transcript) := (V.next (V.view x tape τ)).take (V.msgBound x)
    let output (τ : Transcript) := (V.output (V.view x tape τ)).bind decode
    let count := cut.rounds x-start
    nativeAcceptedWeightedEffect P next output start (V.rounds x-start) history weight =
      ∑ a : Path P start count,
        let t := adaptiveResourceHistory P next start count a history
        let K := adaptivePathKraus P next start count a history
        if (cut.output (cut.view x tape t)).isSome then
          Kᴴ * nativeAcceptedWeightedEffect P next output (cut.rounds x) remaining t weight * K
        else 0 := by
  intro next output count
  let admit (t : Transcript) := (cut.output (cut.view x tape t)).isSome
  have hClock : start+count = cut.rounds x := Nat.add_sub_of_le hTime
  have hRounds : V.rounds x-start = count+remaining := by omega
  have hGuard (a : Path P start count)
      (hBad : admit (adaptiveResourceHistory P next start count a history) = false) (τ : Transcript)
      (hPrefix : adaptiveResourceHistory P next start count a history <+: τ) : output τ = none := by
    let t := adaptiveResourceHistory P next start count a history
    have hLength : t.length = cut.rounds x := by
      rw [adaptiveResourceHistory_length,hHistory,hClock]
    have hTake : τ.take (cut.rounds x) = t :=
      (congrArg τ.take hLength.symm).trans (List.prefix_iff_eq_take.mp hPrefix).symm
    unfold output
    cases h : V.output (V.view x tape τ) with
    | none => rfl
    | some z =>
      have hValid := hAccept τ (by rw [h]; rfl)
      rw [hTake] at hValid
      exact Bool.noConfusion (hBad.symm.trans hValid)
  rw [hRounds]
  exact (nativeAcceptedWeightedEffect_resourceCut P next output admit start count remaining history hGuard weight).trans (by rw [hClock])

/-- The exact weighted target continuation, indexed first by physical
preparation histories and then by the original Four and CCZ histories. -/
noncomputable def protocolNativeWeightedTargetCuts {O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape : Str)
    (start : ℕ) (history : Transcript) (decode : Str → Option O) (weight : O → ℝ) : Matrix (Qubits P.n) (Qubits P.n) ℂ :=
  let x := commonInput lam C
  let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
  let output (tr : Transcript) := (V.output (V.view x tape tr)).bind decode
  let frontCount := front.rounds x-start
  let resourceCount := prior.rounds x-front.rounds x
  let targetCount := (targetReadRounds lam C).length
  ∑ a : Path P start frontCount,
    let first := adaptiveResourceHistory P next start frontCount a history
    let A := adaptivePathKraus P next start frontCount a history
    if (front.output (front.view x tape first)).isSome then
      Aᴴ * (∑ c : Path P (front.rounds x) resourceCount,
        let last := adaptiveResourceHistory P next (front.rounds x) resourceCount c first
        let B := adaptivePathKraus P next (front.rounds x) resourceCount c first
        if (prior.output (prior.view x tape last)).isSome then
          Bᴴ * nativeAcceptedWeightedEffect P next output (prior.rounds x) targetCount last weight * B
        else 0) * A
    else 0

/-- Both accepted-prefix checks of the literal verifier can be imposed
before pairing the weighted output effect with a signed source state. -/
theorem protocolNativeWeightedTargetCuts_eq_literal {O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape : Str)
    (start : ℕ) (history : Transcript) (decode : Str → Option O) (weight : O → ℝ) :
    let x := commonInput lam C
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let output (tr : Transcript) := (V.output (V.view x tape tr)).bind decode
    history.length = start → start ≤ front.rounds x → front.rounds x ≤ prior.rounds x →
    V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (front.output (front.view x tape (τ.take (front.rounds x)))).isSome = true) →
    (∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (prior.output (prior.view x tape (τ.take (prior.rounds x)))).isSome = true) →
    nativeAcceptedWeightedEffect P next output start (V.rounds x-start) history weight =
      protocolNativeWeightedTargetCuts front prior V P lam C tape start history decode weight := by
  intro x next output hLen hStart hFront hTarget hAcceptFront hAcceptPrior
  let frontCount := front.rounds x-start
  let resourceCount := prior.rounds x-front.rounds x
  let targetCount := (targetReadRounds lam C).length
  have hVTime : V.rounds x = front.rounds x+(V.rounds x-front.rounds x) := by omega
  refine (protocolNativeAcceptedWeightedEffect_atCut V front P x tape decode weight start (V.rounds x-front.rounds x)
    history hLen hStart hVTime hAcceptFront).trans ?_
  unfold protocolNativeWeightedTargetCuts
  apply Finset.sum_congr rfl
  intro a _
  let first := adaptiveResourceHistory P next start frontCount a history
  let A := adaptivePathKraus P next start frontCount a history
  let E := nativeAcceptedWeightedEffect P next output (front.rounds x) (V.rounds x-front.rounds x) first weight
  let R := ∑ c : Path P (front.rounds x) resourceCount,
    let last := adaptiveResourceHistory P next (front.rounds x) resourceCount c first
    let B := adaptivePathKraus P next (front.rounds x) resourceCount c first
    if (prior.output (prior.view x tape last)).isSome then
      Bᴴ * nativeAcceptedWeightedEffect P next output (prior.rounds x) targetCount last weight * B
    else 0
  have hFirst : first.length = front.rounds x := by
    rw [adaptiveResourceHistory_length,hLen]
    exact Nat.add_sub_of_le hStart
  have hCut : E = R := protocolNativeAcceptedWeightedEffect_atCut V prior P x tape decode weight (front.rounds x)
    targetCount first hFirst hFront hTarget hAcceptPrior
  exact congrArg (fun W => if (front.output (front.view x tape first)).isSome then Aᴴ * W * A else 0) hCut

private theorem weightedCut_trace_pullback {I : Type*} [Fintype I] [DecidableEq I]
    (K E ρ : Matrix I I ℂ) : ((Kᴴ * E * K) * ρ).trace = (E * (K * ρ * Kᴴ)).trace := by
  calc
    _ = (Kᴴ * (E * (K * ρ))).trace := by simp only [Matrix.mul_assoc]
    _ = ((E * (K * ρ)) * Kᴴ).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Following the admitted original branches transports an arbitrary
incoming matrix by their unnormalized forward Kraus maps. This also
applies to one cross term of a signed source expansion. -/
theorem protocolNativeWeightedTargetCuts_trace {O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape : Str)
    (start : ℕ) (history : Transcript) (decode : Str → Option O) (weight : O → ℝ)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let x := commonInput lam C
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let output (tr : Transcript) := (V.output (V.view x tape tr)).bind decode
    let frontCount := front.rounds x-start
    let resourceCount := prior.rounds x-front.rounds x
    let targetCount := (targetReadRounds lam C).length
    (protocolNativeWeightedTargetCuts front prior V P lam C tape start history decode weight * ρ).trace =
      ∑ a : Path P start frontCount,
        let first := adaptiveResourceHistory P next start frontCount a history
        let A := adaptivePathKraus P next start frontCount a history
        if (front.output (front.view x tape first)).isSome then
          ∑ c : Path P (front.rounds x) resourceCount,
            let last := adaptiveResourceHistory P next (front.rounds x) resourceCount c first
            let B := adaptivePathKraus P next (front.rounds x) resourceCount c first
            if (prior.output (prior.view x tape last)).isSome then
              (nativeAcceptedWeightedEffect P next output (prior.rounds x) targetCount last weight *
                (B * (A * ρ * Aᴴ) * Bᴴ)).trace
            else 0
        else 0 := by
  intro x next output frontCount resourceCount targetCount
  rw [protocolNativeWeightedTargetCuts,Matrix.sum_mul,Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  split
  · rw [weightedCut_trace_pullback,Matrix.sum_mul,Matrix.trace_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split
    · exact weightedCut_trace_pullback _ _ _
    · rw [Matrix.zero_mul,Matrix.trace_zero]
  · rw [Matrix.zero_mul,Matrix.trace_zero]

/-- A retained branch of the exact weighted cut supplies the same
typed CCZ state and public bank on all its original target extensions. -/
theorem protocolNativeWeightedTargetCuts_acceptedState
    {front beforeCCZ prior V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {bank retained : Str → Str} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hMsg : V.msgBound = prior.msgBound) (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape : Str)
    (start : ℕ) (history : Transcript) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let frontCount := front.rounds x-start
    let resourceCount := prior.rounds x-front.rounds x
    history.length = start → start ≤ front.rounds x →
    prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C →
    ∀ (a : Path P start frontCount) (c : Path P (front.rounds x) resourceCount),
    let first := adaptiveResourceHistory P next start frontCount a history
    let last := adaptiveResourceHistory P next (front.rounds x) resourceCount c first
    (prior.output (prior.view x tape last)).isSome = true →
    (front.output (front.view x tape first)).isSome = true ∧
      ∃ (R : NativeCCZRun v depth (Pprep lam C).n) (s : NativeCCZKeyState v),
        R.jobs = protocolPreparationJobs lam C ∧
        R.orders = protocolDistillationOrderTable lam C (front.coinLen x-(protocolPreparationCoinWidths lam C).sum) tape ∧
        ∀ tr : Transcript, last <+: tr →
          let view := V.view x tape tr
          (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true ∧
          R.stateAt split tracks (beforeCCZ.rounds x) (V.msgBound x) tr = some s ∧
          retained view = encOpt (some s.verifierState.code) ∧
          bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] := by
  intro x μ v depth next frontCount resourceCount hHistory hStart hPrior a c first last hAccept
  have hFront : front.rounds x ≤ prior.rounds x :=
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans_eq hPrior.symm
  have hFirst : first.length = front.rounds x := by
    rw [adaptiveResourceHistory_length,hHistory]
    exact Nat.add_sub_of_le hStart
  have hLast : last.length = prior.rounds x := by
    rw [adaptiveResourceHistory_length,hFirst]
    exact Nat.add_sub_of_le hFront
  have hFirstTake : last.take (front.rounds x) = first := by
    rw [← hFirst]
    exact List.take_left
  obtain ⟨hAccepted,R,s,hJobs,hOrder,hFrozen⟩ := targetAcceptedPrior_extension hRun hMsg lam C tape last hPrior hLast hAccept
  have hPassed : (front.output (front.view x tape first)).isSome = true :=
    (congrArg (fun tr => (front.output (front.view x tape tr)).isSome) hFirstTake).symm.trans hAccepted
  exact ⟨hPassed,R,s,hJobs,hOrder,hFrozen⟩

end QSampVerif.HNTest.NativeMeasurement
