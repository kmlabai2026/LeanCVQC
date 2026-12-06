import Theorems.Lem_QSampVerif_ProtocolRetainedFourDecoration

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 11000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open scoped Classical

variable {v depth bits base ambient sourceRounds gates reports : ℕ}
variable {π : Equiv.Perm (Fin (3*7^v))} {tapes keys : List Str}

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
  have hPass' (tail : Transcript) (i : Fin (rounds (protocolPreparationJobs lam C) depth)) :
      R.literalVerdicts (front := front) (V := V) x (past++tail) i.val = true := by
    have hAt : cut+1+i.val < past.length := by
      rw [hLength]
      have hi := i.isLt
      omega
    have hFull : cut+1+i.val < (past++tail).length := by rw [List.length_append]; omega
    have hEq : R.literalVerdicts (front := front) (V := V) x (past++tail) i.val =
        R.literalVerdicts (front := front) (V := V) x past i.val := by
      rw [literalVerdicts,dif_pos ⟨i.isLt,hFull⟩,literalVerdicts,dif_pos ⟨i.isLt,hAt⟩]
      rw [List.getElem_append_left (show front.rounds x+1+i.val < past.length from hAt)]
    exact hEq.trans (hPass i)
  constructor
  · intro tail ht
    have hLen : (past++tail).length = cut+1+(four+decorate) := by
      rw [List.length_append,hLength,ht,Nat.add_assoc]
    exact (R.literalPrefix_afterFour hCB hState hRoute lam C tape (past++tail) (four+decorate)
      hLen le_rfl hClock (hFront' tail) (hContext _ (List.prefix_append _ _)) (hPass' tail)).1
  · intro tail ht
    let j : Fin (gadgetTerminalJobIndices (protocolPreparationJobs lam C)).length := ⟨tail.length,ht⟩
    have hLen : (past++tail).length = cut+1+(four+j.val) := by
      rw [List.length_append,hLength,Nat.add_assoc]
    have hShort : four+j.val < protocolFourAndGadgetRounds lam C := Nat.add_lt_add_left ht _
    exact R.literalDecorationNext hCB hState hRoute hTerminal hTerminalRoute lam C tape (past++tail) j
      hLen hShort hClock (hFront' tail) (hContext _ (List.prefix_append _ _)) hBounds hGates (hPass' tail)

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
