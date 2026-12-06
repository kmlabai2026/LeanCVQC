import Theorems.Lem_QSampVerif_ProtocolFourLiteralAcceptance
import Theorems.Lem_QSampVerif_ProtocolFourDecoratedForest

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10500

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open scoped Classical

variable {v depth bits base ambient sourceRounds gates reports : ℕ}
variable {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
variable (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- At the clock following the original Four checks, no new reply can
change their acceptance during the original terminal CNOT decoration. -/
theorem literalPrefix_afterFour {front V : ClassicalVerifier} {context bounds reveal send check fourSend fourCheck : Str → Str}
    (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front V reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec V send fourSend check fourCheck)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : Transcript) (k : ℕ) :
    let x := commonInput lam C
    let cut := front.rounds x
    let total := protocolFourAndGadgetRounds lam C
    tr.length = cut+1+k → k ≤ total → rounds jobs depth = protocolFourDistillationRounds lam C →
    (front.output (front.view x tape (tr.take cut))).isSome = true →
    context (V.view x tape tr) = contextWord v depth bits base sourceRounds π jobs tapes keys →
    (∀ i : Fin (rounds jobs depth), R.literalVerdicts (front := front) (V := V) x tr i.val = true) →
    V.output (V.view x tape tr) = some [] ∧
      (k < total → V.next (V.view x tape tr) = send (tup [V.view x tape tr,unary k])) := by
  intro x cut total hLen hTotal hClock hFront hContext hPass
  have hChecks (i : Fin k) : R.literalVerdicts (front := front) (V := V) x tr i.val = true := by
    by_cases hIn : i.val < rounds jobs depth
    · exact hPass ⟨i.val,hIn⟩
    · unfold literalVerdicts
      rw [dif_neg (fun h => hIn h.1)]
  obtain ⟨hOutput,hSend⟩ := R.literalPrefix_original hCB hState hRoute lam C tape tr k hLen hTotal hClock hFront hContext
  exact ⟨hOutput.mpr hChecks,fun hi => hSend.trans (if_pos ⟨hi,hChecks⟩)⟩

/-- The literal CNOT decoration command on a passing Four prefix is
the program on the selected surviving wires of that job. -/
theorem literalDecorationNext {front V : ClassicalVerifier}
    {context bounds reveal send check fourSend fourCheck terminalSend terminalCommand : Str → Str}
    (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front V reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec V send fourSend check fourCheck)
    (hTerminal : ProtocolFourTerminalCallbacks context bounds terminalSend terminalCommand)
    (hTerminalRoute : ProtocolFourTerminalRoute V send terminalSend)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : Transcript)
    (j : Fin (gadgetTerminalJobIndices jobs).length) :
    let x := commonInput lam C
    let cut := front.rounds x
    let four := protocolFourDistillationRounds lam C
    let k := four+j.val
    tr.length = cut+1+k → k < protocolFourAndGadgetRounds lam C → rounds jobs depth = four →
    (front.output (front.view x tape (tr.take cut))).isSome = true →
    context (V.view x tape tr) = contextWord v depth bits base sourceRounds π jobs tapes keys →
    bounds x = tup [unary ambient,unary gates,unary reports] → 2*(3*7^v) ≤ gates →
    (∀ i : Fin (rounds jobs depth), R.literalVerdicts (front := front) (V := V) x tr i.val = true) →
    V.next (V.view x tape tr) = gadgetTerminalProgram v (R.gadgetPlace j) gates reports := by
  intro x cut four k hLen hTotal hClock hFront hContext hBounds hGates hPass
  let plans := preparationRosterPlans v depth bits π jobs tapes
  let copies := mbqcVerifierCopies 0 0 sourceRounds plans
  let reveals := preparationRosterRevealRows v depth bits π jobs tapes
  let roster := preparationSelectedRosterBank v base jobs reveals copies keys
  let perm := wireList (List.ofFn π)
  let order := tup ((secrets tapes).map fun bit => [bit])
  let job := (gadgetTerminalJobIndices jobs)[j]
  let leaf := preparationRosterGadgetPlacement v depth bits base ambient sourceRounds π jobs tapes keys R.rows R.fits R.keyCount j
  obtain ⟨hLeaves,hRecord⟩ := preparationRosterGadgetPlacement_record v depth bits base ambient sourceRounds π jobs tapes keys
    R.rows R.fits R.keyCount j
  have hJob : job < roster.length := by
    change job < (preparationSelectedRosterBank v base jobs reveals copies keys).length
    simp only [preparationSelectedRosterBank,List.length_map,List.length_range]
    exact (gadgetTerminalJobIndices_valid jobs job (List.getElem_mem j.isLt)).1
  have hRow : roster[job]'hJob =
      tup (preparationSelectedRunBank .cnotPair v base leaf.first copies keys leaf.selected) :=
    Option.some.inj ((List.getElem?_eq_getElem hJob).symm.trans hRecord)
  have hNonempty : 0 < leaf.selected.length := by
    rw [show leaf.selected.length = 4^depth from hLeaves]
    positivity
  have hSend := (R.literalPrefix_afterFour hCB hState hRoute lam C tape tr k
    hLen hTotal.le hClock hFront hContext hPass).2 hTotal
  refine hSend.trans ((hTerminalRoute lam C tape tr j.val).trans ?_)
  rw [hTerminal.1 V x tape tr depth v ambient gates reports jobs roster perm order j hJob hContext hBounds,hRow]
  exact hTerminal.2 leaf keys hNonempty gates reports hGates

/-- Only the selected surviving wire embedding is needed to compare
the original terminal decoration programs. -/
theorem gadgetTerminalProgram_eq_of_survivorWires
    {bits' base' sourceRounds' : ℕ} {π' : Equiv.Perm (Fin (3*7^v))} {tapes' keys' : List Str}
    (S : FourRosterReplay v depth bits' base' ambient sourceRounds' gates reports π' jobs tapes' keys')
    (hPlace : R.originalWirePlacement = S.originalWirePlacement)
    (j : Fin (gadgetTerminalJobIndices jobs).length) :
    gadgetTerminalProgram v (R.gadgetPlace j) gates reports = gadgetTerminalProgram v (S.gadgetPlace j) gates reports := by
  rw [R.gadgetPlace_eq_forestLeaf j,S.gadgetPlace_eq_forestLeaf j,hPlace]

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
