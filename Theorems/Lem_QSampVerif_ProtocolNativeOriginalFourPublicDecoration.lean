import Theorems.Lem_QSampVerif_ProtocolLiteralFourDecorationPath
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalFourDecorationCut
import Theorems.Lem_QSampVerif_NativeAdaptivePrefixShift

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 11100

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open scoped Classical Matrix

namespace FourRosterReplay

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- The public decoration callback uses the relative raw path and the
actual surviving wire addresses. -/
noncomputable def originalRosterPublicDecorationNext (cap : ℕ) (tail : Transcript) : Str :=
  if h : tail.length < (gadgetTerminalJobIndices jobs).length then
    (gadgetTerminalProgram v (R.gadgetPlace ⟨tail.length,h⟩) gates reports).take cap
  else []

theorem originalRosterPublicDecorationNext_eq_of_wirePlacement {bits' base' sourceRounds' : ℕ}
    {π' : Equiv.Perm (Fin (3*7^v))} {tapes' keys' : List Str}
    (Q : FourRosterReplay v d bits' base' ambient sourceRounds' gates reports π' jobs tapes' keys')
    (hPlace : R.originalWirePlacement = Q.originalWirePlacement) (cap : ℕ) :
    R.originalRosterPublicDecorationNext cap = Q.originalRosterPublicDecorationNext cap := by
  funext tail
  unfold originalRosterPublicDecorationNext
  by_cases h : tail.length < (gadgetTerminalJobIndices jobs).length
  · simp only [dif_pos h,R.gadgetTerminalProgram_eq_of_survivorWires Q hPlace]
  · simp only [dif_neg h]

end FourRosterReplay

/-- After a passing original Four path, every actual decoration reply
uses the same public ciphertext operator at the same clock as a
relative replay. The appended records give the literal original
accepted start of the CCZ window. -/
theorem protocolNativeOriginalFour_publicDecoration
    {front beforeCCZ prior V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {bank retained context bounds reveal send check fourSend fourCheck terminalSend terminalCommand : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hCCZ : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front beforeCCZ reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec beforeCCZ send fourSend check fourCheck)
    (hTerminal : ProtocolFourTerminalCallbacks context bounds terminalSend terminalCommand)
    (hTerminalRoute : ProtocolFourTerminalRoute beforeCCZ send terminalSend)
    {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {tapes keys : List Str}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (tape : Str) (past : Transcript)
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π (protocolPreparationJobs lam C) tapes keys) :
    let x := commonInput lam C
    let start := front.rounds x+1+protocolFourDistillationRounds lam C
    let count := protocolGadgetTerminalRounds lam C
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let pub := R.originalRosterPublicDecorationNext (V.msgBound x)
    past.length = start →
    FourRosterReplay.rounds (protocolPreparationJobs lam C) d = protocolFourDistillationRounds lam C →
    beforeCCZ.rounds x ≤ prior.rounds x →
    (∀ τ, τ.length < prior.rounds x → V.next (V.view x tape τ) = prior.next (prior.view x tape τ)) →
    (front.output (front.view x tape (past.take (front.rounds x)))).isSome = true →
    (∀ τ, past <+: τ → context (beforeCCZ.view x tape τ) = FourRosterReplay.contextWord v d bits base sourceRounds π
      (protocolPreparationJobs lam C) tapes keys) →
    bounds x = tup [unary ambient,unary gates,unary reports] → 2*(3*7^v) ≤ gates →
    (∀ i : Fin (FourRosterReplay.rounds (protocolPreparationJobs lam C) d),
      R.literalVerdicts (front := front) (V := beforeCCZ) x past i.val = true) →
    (∀ a : Path P start count,
      let tail := adaptiveResourceHistory P pub start count a []
      adaptiveResourceHistory P next start count a past = past++tail ∧
      adaptivePathKraus P next start count a past = adaptivePathKraus P pub start count a [] ∧
      beforeCCZ.output (beforeCCZ.view x tape (past++tail)) = some []) ∧
    (∑ a : Path P start count, (adaptivePathKraus P pub start count a [])ᴴ *
      adaptivePathKraus P pub start count a []) = 1 := by
  intro x start count next pub hPast hRounds hBefore hNextPrior hFront hContext hBounds hGates hFour
  obtain ⟨hPass,hSend⟩ := R.literalDecorationPath hCB hState hRoute hTerminal hTerminalRoute lam C tape past
    hPast hRounds hFront hContext hBounds hGates hFour
  have hStop : beforeCCZ.rounds x = start+count := by
    rw [hCCZ.2.2.2.1 lam C,protocolFourAndGadgetRounds]
    exact (Nat.add_assoc _ _ _).symm
  have hPublic (tail : Transcript) (ht : tail.length < count) :
      next (past++tail) = pub tail := by
    have hShort : (past++tail).length < beforeCCZ.rounds x := by
      rw [List.length_append,hPast,hStop]
      exact Nat.add_lt_add_left ht _
    have ht' : tail.length < (gadgetTerminalJobIndices (protocolPreparationJobs lam C)).length := ht
    unfold next pub FourRosterReplay.originalRosterPublicDecorationNext
    rw [hNextPrior _ (hShort.trans_le hBefore),hCCZ.2.2.2.2.1 x tape _ hShort,hSend tail ht,dif_pos ht']
  refine ⟨?_,adaptivePathKraus_gram P pub start count []⟩
  intro a tail
  have hRecord := adaptiveResourceHistoryKraus_prefixShift P next pub past count hPublic start a
  refine ⟨hRecord.1,hRecord.2,hPass tail ?_⟩
  simp only [tail,adaptiveResourceHistory_length,List.length_nil,Nat.zero_add]
  rfl

end QSampVerif.HNTest.NativeMeasurement
