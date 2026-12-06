import Theorems.Lem_QSampVerif_ProtocolNativeRetainedFourReadout
import Theorems.Lem_QSampVerif_NativeAdaptiveResourceCut

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 10200
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript TriorthogonalCCZ RealCompilerLayout
open scoped Classical Matrix MatrixOrder

attribute [local irreducible] protocolScale

/-- The original Section 10 physical response schedule hands its
accepted density and the same complete raw transcript to the
compiled target reader. The guard is the already authenticated
original CCZ controller state. -/
theorem protocolNativeRetainedFourOutput_cczTargetCut
    (beforeCCZ prior V : ClassicalVerifier) (P : Prover)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (history : Transcript)
    {v d ambient : ℕ} (R : NativeCCZRun v d ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    let x := commonInput lam C
    let begin := beforeCCZ.rounds x
    let count := protocolCCZDistillationRounds lam C
    let stop := prior.rounds x
    let remaining := (targetReadRounds lam C).length
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let state (tr : Transcript) := R.stateAt split tracks begin (V.msgBound x) tr
    let record (a : Path P begin count) := adaptiveResourceHistory P next begin count a history
    let outer (a : Path P begin count) := adaptivePathKraus P next begin count a history
    history.length = begin → stop = begin+count → V.rounds x = stop+remaining →
    (∀ tr, history <+: tr → prior.output (prior.view x tape tr) = (state tr).map (fun _ => [])) →
    (∀ tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take stop))).isSome = true) →
    (∀ ρ, protocolNativeRetainedFourOutput V lam C P begin tape history ρ =
      ∑ a : Path P begin count, if (state (record a)).isSome then
        protocolNativeRetainedFourOutput V lam C P stop tape (record a) (outer a * ρ * (outer a)ᴴ)
      else 0) ∧
    (∑ a : Path P begin count, if (state (record a)).isSome then (outer a)ᴴ * outer a else 0) ≤ 1 := by
  intro x begin count stop remaining next state record outer hHistory hStop hTarget hState hAccept
  let admit (tr : Transcript) := (state tr).isSome
  let output (tr : Transcript) := (V.output (V.view x tape tr)).bind
    (fun z => nativeOutputWord (compiledTargetCircuit lam C).outW.length (some z))
  have hRounds : V.rounds x-begin = count+(V.rounds x-stop) := by omega
  have hRejected (a : Path P begin count) :
      admit (record a) = false → ∀ tr, record a <+: tr → output tr = none := by
    intro hFail tr hPrefix
    have hAt : (record a).length = stop :=
      (adaptiveResourceHistory_length P next begin count a history).trans
        ((congrArg (·+count) hHistory).trans hStop.symm)
    have hPrefixHistory : history <+: record a := List.prefix_append _ _
    have hTake : tr.take stop = record a := by
      obtain ⟨rest,rfl⟩ := hPrefix
      rw [← hAt,List.take_append_length]
    have hNone : prior.output (prior.view x tape (record a)) = none := by
      rw [hState (record a) hPrefixHistory]
      have hs : state (record a) = none := by
        change (state (record a)).isSome = false at hFail
        cases e : state (record a) with
        | none => rfl
        | some k => exact Bool.noConfusion ((congrArg Option.isSome e).symm.trans hFail)
      rw [hs]
      rfl
    cases hRaw : V.output (V.view x tape tr) with
    | none => simp only [output,hRaw,Option.bind_none]
    | some z =>
      have hOk : (V.output (V.view x tape tr)).isSome = true := by rw [hRaw]; rfl
      have hContr := hAccept tr hOk
      rw [hTake,hNone] at hContr
      exact Bool.noConfusion hContr
  refine ⟨?_,adaptiveResourceCut_jointKraus P next admit begin count history⟩
  intro ρ
  funext w
  change nativeAcceptedOutput P next output begin (V.rounds x-begin) history ρ w = _
  rw [hRounds,nativeAcceptedOutput_resourceCut P next output admit begin count (V.rounds x-stop) history hRejected]
  rw [← hStop]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  split <;> rfl

end QSampVerif.HNTest.NativeMeasurement
