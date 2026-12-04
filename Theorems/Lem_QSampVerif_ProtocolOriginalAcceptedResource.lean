import Theorems.Lem_QSampVerif_NativeAdaptiveResourceCut
import Theorems.Lem_QSampVerif_ProtocolCCZNativePair
import Theorems.Lem_QSampVerif_ProtocolTargetRoundSchedule

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TrapCode TriorthogonalCCZ
open scoped Matrix Classical
attribute [local irreducible] protocolScale

/-- The resources passed to the original target verifier are the
literal accepted branches of the original adaptive verifier through
disclosure, Four, gadget decoration, and CCZ distillation. This
decomposition preserves the full state and every raw reply of an
arbitrary physical prover. -/
theorem protocolOriginalAcceptedResourceCut
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (history : Transcript)
    (hHistory : history.length = front.rounds (commonInput lam C))
    (hPrior : prior.rounds (commonInput lam C) = front.rounds (commonInput lam C)+1+protocolThroughCCZRounds lam C)
    (hTarget : V.rounds (commonInput lam C) = prior.rounds (commonInput lam C)+(targetReadRounds lam C).length)
    (hReject : ∀ tr, let x := commonInput lam C
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = false → V.output (V.view x tape tr) = none)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (symbol : Str) :
    let x := commonInput lam C
    let start := front.rounds x
    let count := 1+protocolThroughCCZRounds lam C
    let remaining := (targetReadRounds lam C).length
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    verifierAcceptedSuffix V P x tape start (V.rounds x-start) history ρ symbol =
      ∑ a : Path P start count,
        let t := adaptiveResourceHistory P next start count a history
        let K := adaptivePathKraus P next start count a history
        if (prior.output (prior.view x tape t)).isSome then
          verifierAcceptedSuffix V P x tape (prior.rounds x) remaining t (K * ρ * Kᴴ) symbol
        else 0 := by
  intro x start count remaining next
  let answer (tr : Transcript) := V.output (V.view x tape tr)
  let admit (tr : Transcript) := (prior.output (prior.view x tape tr)).isSome
  have hClock : start+count = prior.rounds x := by
    change prior.rounds x = start+1+protocolThroughCCZRounds lam C at hPrior
    simp only [count,← Nat.add_assoc,hPrior]
  have hRemaining : V.rounds x-start = count+remaining := by
    change V.rounds x = prior.rounds x+remaining at hTarget
    rw [hTarget,← hClock,Nat.add_assoc,Nat.add_sub_cancel_left]
  have hGuard (a : Path P start count)
      (ht : admit (adaptiveResourceHistory P next start count a history) = false) (tr : Transcript)
      (hp : adaptiveResourceHistory P next start count a history <+: tr) : answer tr = none := by
    let cut := adaptiveResourceHistory P next start count a history
    have hLength : cut.length = prior.rounds x := by
      rw [adaptiveResourceHistory_length,hHistory,hClock]
    obtain ⟨tail,h⟩ := hp
    have hTake : tr.take (prior.rounds x) = cut := by rw [← h,← hLength,List.take_left]
    apply hReject
    rw [hTake]
    exact ht
  unfold verifierAcceptedSuffix
  rw [hRemaining,← hClock]
  exact nativeAcceptedOutput_resourceCut P next answer admit start count remaining history hGuard ρ symbol

/-- The accepted resource branch uses the typed CCZ controller state
read from that same actual raw history and the original preparation
roster. It also passed the original Four and terminal gadget checks. -/
theorem protocolOriginalAcceptedResourceState
    {front beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {bank retained : Str → Str} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (P : Prover) (next : Transcript → Str) (lam : ℕ) (C : TargetCircuit) (tape : Str) (history : Transcript)
    (hHistory : history.length = front.rounds (commonInput lam C))
    (raw : Path P (front.rounds (commonInput lam C)) (1+protocolThroughCCZRounds lam C)) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let t := adaptiveResourceHistory P next (front.rounds x) (1+protocolThroughCCZRounds lam C) raw history
    (prior.output (prior.view x tape t)).isSome = true →
    ∃ (R : NativeCCZRun v depth (Pprep lam C).n) (state : NativeCCZKeyState v),
      (beforeCCZ.output (beforeCCZ.view x tape (t.take (beforeCCZ.rounds x)))).isSome = true ∧
      R.jobs = protocolPreparationJobs lam C ∧ R.horizon = protocolCCZDistillationRounds lam C ∧
      R.orders = protocolDistillationOrderTable lam C (front.coinLen x-(protocolPreparationCoinWidths lam C).sum) tape ∧
      R.stateAt split tracks (beforeCCZ.rounds x) (prior.msgBound x) t = some state ∧
      bank (prior.view x tape t) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
      retained (prior.view x tape t) = encOpt (some state.verifierState.code) := by
  intro x μ v depth t hAdmit
  have hTakeHistory : t.take history.length = history := by
    unfold t adaptiveResourceHistory
    exact List.take_left
  have hTake : t.take (front.rounds x) = history :=
    (congrArg (fun n => t.take n) hHistory.symm).trans hTakeHistory
  have hFront : (front.output (front.view x tape history)).isSome = true := by
    cases h : front.output (front.view x tape history) with
    | none =>
      have hFail : front.output (front.view x tape (t.take (front.rounds x))) = none :=
        (congrArg (fun tr => front.output (front.view x tape tr)) hTake).trans h
      have hReject := hRun.1 lam C tape t hFail
      rw [hReject] at hAdmit
      contradiction
    | some _ => rfl
  obtain ⟨R,hJobs,hHorizon,hOrders,hState⟩ := hRun.2.1 lam C tape history hHistory hFront
  obtain ⟨hBank,hRetained,hOutput,_⟩ := hState t hTake
  change prior.output (prior.view x tape t) =
    (if (beforeCCZ.output (beforeCCZ.view x tape (t.take (beforeCCZ.rounds x)))).isSome then
      (R.stateAt split tracks (beforeCCZ.rounds x) (prior.msgBound x) t).map (fun _ => []) else none) at hOutput
  change retained (prior.view x tape t) =
    encOpt ((R.stateAt split tracks (beforeCCZ.rounds x) (prior.msgBound x) t).map
      (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) at hRetained
  have hFour : (beforeCCZ.output (beforeCCZ.view x tape (t.take (beforeCCZ.rounds x)))).isSome = true := by
    cases h : (beforeCCZ.output (beforeCCZ.view x tape (t.take (beforeCCZ.rounds x)))).isSome
    · simp only [h,if_false,Bool.false_eq_true] at hOutput
      rw [hOutput] at hAdmit
      contradiction
    · rfl
  rw [hFour,if_pos rfl] at hOutput
  cases h : R.stateAt split tracks (beforeCCZ.rounds x) (prior.msgBound x) t with
  | none =>
    rw [h,Option.map_none] at hOutput
    rw [hOutput] at hAdmit
    contradiction
  | some state =>
    refine ⟨R,state,hFour,hJobs,hHorizon,hOrders,h,hBank,?_⟩
    rw [h,Option.map_some] at hRetained
    exact hRetained

end QSampVerif.HNTest.NativeMeasurement
