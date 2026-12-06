import Theorems.Lem_QSampVerif_ProtocolRetainedFourDecoration

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 11000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open scoped Classical

variable {v depth bits base ambient sourceRounds gates reports : ℕ}
variable {π : Equiv.Perm (Fin (3*7^v))} {tapes keys : List Str}

/-- Binary Four verdicts depend on their original report before the
decoration suffix. All later raw replies leave each such verdict fixed. -/
theorem literalVerdicts_append_of_complete {front V : ClassicalVerifier} {jobs : List PreparationTreeKind}
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)
    (x : Str) (past tail : Transcript)
    (hLength : front.rounds x+1+rounds jobs depth ≤ past.length)
    (i : Fin (rounds jobs depth)) :
    R.literalVerdicts (front := front) (V := V) x (past++tail) i.val =
      R.literalVerdicts (front := front) (V := V) x past i.val := by
  have hAt : front.rounds x+1+i.val < past.length :=
    (Nat.add_lt_add_left i.isLt _).trans_le hLength
  have hFull : front.rounds x+1+i.val < (past++tail).length :=
    hAt.trans_le (List.prefix_append past tail).length_le
  rw [literalVerdicts,dif_pos ⟨i.isLt,hFull⟩,literalVerdicts,dif_pos ⟨i.isLt,hAt⟩,List.getElem_append_left hAt]

/-- Complete the public decoration suffix after the original passing
Four check. Every decoration reply is accepted at its final clock. -/
theorem literalAcceptDecoration {front V : ClassicalVerifier}
    {context bounds reveal send check fourSend fourCheck : Str → Str}
    (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front V reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec V send fourSend check fourCheck)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (past : Transcript)
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π (protocolPreparationJobs lam C) tapes keys) :
    let x := commonInput lam C
    let cut := front.rounds x
    let four := protocolFourDistillationRounds lam C
    let decorate := protocolGadgetTerminalRounds lam C
    past.length = cut+1+four → rounds (protocolPreparationJobs lam C) depth = four →
    (front.output (front.view x tape (past.take cut))).isSome = true →
    (∀ tr, past <+: tr → context (V.view x tape tr) = contextWord v depth bits base sourceRounds π
      (protocolPreparationJobs lam C) tapes keys) →
    (∀ i : Fin (rounds (protocolPreparationJobs lam C) depth),
      R.literalVerdicts (front := front) (V := V) x past i.val = true) →
    ∀ tail : Transcript, tail.length = decorate → V.output (V.view x tape (past++tail)) = some [] := by
  intro x cut four decorate hLength hClock hFront hContext hPass tail ht
  have hPrior : cut ≤ past.length := by rw [hLength]; omega
  have hFront' : (front.output (front.view x tape ((past++tail).take cut))).isSome = true := by
    rw [List.take_append_of_le_length hPrior]
    exact hFront
  have hLen : (past++tail).length = cut+1+(four+decorate) :=
    List.length_append.trans ((congrArg₂ Nat.add hLength ht).trans (Nat.add_assoc _ _ _))
  have hComplete : cut+1+rounds (protocolPreparationJobs lam C) depth ≤ past.length := by rw [hLength,hClock]
  have hPass' (i : Fin (rounds (protocolPreparationJobs lam C) depth)) :
      R.literalVerdicts (front := front) (V := V) x (past++tail) i.val = true :=
    (R.literalVerdicts_append_of_complete x past tail hComplete i).trans (hPass i)
  exact (R.literalPrefix_afterFour hCB hState hRoute lam C tape (past++tail) (four+decorate)
    hLen le_rfl hClock hFront' (hContext _ (List.prefix_append _ _)) hPass').1

/-- The same accepted original Four replies govern all following
decoration paths. At every decoration clock the verifier sends the
terminal program on the corresponding retained Four root. -/
theorem literalDecorationPath {front V : ClassicalVerifier}
    {context bounds reveal send check fourSend fourCheck terminalSend terminalCommand : Str → Str}
    (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front V reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec V send fourSend check fourCheck)
    (hTerminal : ProtocolFourTerminalCallbacks context bounds terminalSend terminalCommand)
    (hTerminalRoute : ProtocolFourTerminalRoute V send terminalSend)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (past : Transcript)
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π (protocolPreparationJobs lam C) tapes keys) :
    let x := commonInput lam C
    let cut := front.rounds x
    let four := protocolFourDistillationRounds lam C
    let decorate := protocolGadgetTerminalRounds lam C
    past.length = cut+1+four → rounds (protocolPreparationJobs lam C) depth = four →
    (front.output (front.view x tape (past.take cut))).isSome = true →
    (∀ tr, past <+: tr → context (V.view x tape tr) = contextWord v depth bits base sourceRounds π
      (protocolPreparationJobs lam C) tapes keys) →
    bounds x = tup [unary ambient,unary gates,unary reports] → 2*(3*7^v) ≤ gates →
    (∀ i : Fin (rounds (protocolPreparationJobs lam C) depth),
      R.literalVerdicts (front := front) (V := V) x past i.val = true) →
    (∀ tail : Transcript, tail.length = decorate → V.output (V.view x tape (past++tail)) = some []) ∧
    ∀ (tail : Transcript) (ht : tail.length < decorate), V.next (V.view x tape (past++tail)) =
      gadgetTerminalProgram v (R.gadgetPlace ⟨tail.length,ht⟩) gates reports := by
  intro x cut four decorate hLength hClock hFront hContext hBounds hGates hPass
  have hFront' (tail : Transcript) : (front.output (front.view x tape ((past++tail).take cut))).isSome = true := by
    rw [List.take_append_of_le_length (show cut ≤ past.length by omega)]
    exact hFront
  have hLength' : cut+1+rounds (protocolPreparationJobs lam C) depth ≤ past.length := by rw [hLength,hClock]
  have hPass' (tail : Transcript) (i : Fin (rounds (protocolPreparationJobs lam C) depth)) :
      R.literalVerdicts (front := front) (V := V) x (past++tail) i.val = true :=
    (R.literalVerdicts_append_of_complete x past tail hLength' i).trans (hPass i)
  constructor
  · exact R.literalAcceptDecoration hCB hState hRoute lam C tape past hLength hClock hFront hContext hPass
  · intro tail ht
    let j : Fin (gadgetTerminalJobIndices (protocolPreparationJobs lam C)).length := ⟨tail.length,ht⟩
    have hLen : (past++tail).length = cut+1+(four+j.val) := by
      rw [List.length_append,hLength,Nat.add_assoc]
    have hShort : four+j.val < protocolFourAndGadgetRounds lam C := Nat.add_lt_add_left ht _
    exact R.literalDecorationNext hCB hState hRoute hTerminal hTerminalRoute lam C tape (past++tail) j
      hLen hShort hClock (hFront' tail) (hContext _ (List.prefix_append _ _)) hBounds hGates (hPass' tail)

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
