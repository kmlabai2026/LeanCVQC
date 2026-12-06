import Theorems.Lem_QSampVerif_ProtocolOriginalFourPriorGuard
import Theorems.Lem_QSampVerif_ProtocolNativeRetainedFourReadout
import Theorems.Lem_QSampVerif_NativeAdaptiveResourceCut

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open RealCompilerLayout
open scoped Classical Matrix MatrixOrder

attribute [local irreducible] protocolScale

/-- Split the kept original Four readout at the actual decoration cut.
Each genuine passing raw path carries its original Kraus operator into
the CCZ continuation and the sum of the path effects stays bounded by
the incoming identity. -/
theorem protocolNativeRetainedFourOutput_decorationCut
    {front beforeCCZ prior V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {bank retained reveal send check : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hCCZ : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourStageState front beforeCCZ reveal send check)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (tape : Str) (past : Transcript) :
    let x := commonInput lam C
    let start := front.rounds x+1+protocolFourDistillationRounds lam C
    let count := protocolGadgetTerminalRounds lam C
    let stop := beforeCCZ.rounds x
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let admit (tr : Transcript) := (beforeCCZ.output (beforeCCZ.view x tape tr)).isSome
    prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C →
    V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    past.length = start →
    (∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (front.output (front.view x tape (τ.take (front.rounds x)))).isSome = true) →
    (∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (prior.output (prior.view x tape (τ.take (prior.rounds x)))).isSome = true) →
    (∀ ρ, protocolNativeRetainedFourOutput V lam C P start tape past ρ =
      ∑ a : Path P start count,
        let t := adaptiveResourceHistory P next start count a past
        let K := adaptivePathKraus P next start count a past
        if admit t then protocolNativeRetainedFourOutput V lam C P stop tape t (K * ρ * Kᴴ) else 0) ∧
    (∑ a : Path P start count,
      let t := adaptiveResourceHistory P next start count a past
      let K := adaptivePathKraus P next start count a past
      if admit t then Kᴴ * K else 0) ≤ 1 := by
  intro x start count stop next admit hPrior hTarget hPast hAcceptFront hAcceptPrior
  have hStop : stop = start+count := by
    change beforeCCZ.rounds x = _
    rw [hCCZ.2.2.2.1 lam C,protocolFourAndGadgetRounds]
    exact (Nat.add_assoc _ _ _).symm
  have hStopPrior : stop ≤ prior.rounds x := by
    change beforeCCZ.rounds x ≤ _
    rw [hCCZ.2.2.2.1 lam C,hPrior,protocolThroughCCZRounds]
    exact Nat.add_le_add_left (Nat.le_add_right _ _) _
  have hStopTarget : stop ≤ V.rounds x := hStopPrior.trans (by rw [hTarget]; exact Nat.le_add_right _ _)
  have hDuration : V.rounds x-start = count+(V.rounds x-stop) := by omega
  let output (τ : Transcript) := (V.output (V.view x tape τ)).bind
    (fun z => nativeOutputWord (compiledTargetCircuit lam C).outW.length (some z))
  have hReject (a : Path P start count) :
      let t := adaptiveResourceHistory P next start count a past
      admit t = false → ∀ τ, t <+: τ → output τ = none := by
    intro t hFail τ hPrefix
    have hLength : t.length = stop := by
      dsimp only [t]
      rw [adaptiveResourceHistory_length,hPast,hStop]
    have hTake : τ.take stop = t := by
      obtain ⟨tail,rfl⟩ := hPrefix
      rw [← hLength,List.take_append_length]
    cases he : V.output (V.view x tape τ) with
    | none => simp only [output,he,Option.bind_none]
    | some z =>
      have ha : (V.output (V.view x tape τ)).isSome = true := by simp only [he,Option.isSome_some]
      have hAdmit := protocolAcceptedPrior_passesDecoration hCCZ hFour lam C tape τ hPrior
        (hAcceptFront τ ha) (hAcceptPrior τ ha)
      change (beforeCCZ.output (beforeCCZ.view x tape (τ.take stop))).isSome = true at hAdmit
      rw [hTake] at hAdmit
      change admit t = true at hAdmit
      exfalso
      exact Bool.noConfusion (hFail.symm.trans hAdmit)
  refine ⟨?_,adaptiveResourceCut_jointKraus P next admit start count past⟩
  intro ρ
  funext o
  change nativeAcceptedOutput P next output start (V.rounds x-start) past ρ o = _
  rw [hDuration,nativeAcceptedOutput_resourceCut P next output admit start count (V.rounds x-stop) past hReject]
  rw [← hStop]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  split <;> rfl

end QSampVerif.HNTest.NativeMeasurement
