import Theorems.Lem_QSampVerif_ProtocolGadgetTerminalPair

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeRoundSerializer NativeFixedTranscript Distillation

/-- The controller's context is assembled from the literal accepted bank
and order bits read from the same verifier tape. -/
def ProtocolFourRosterContextSpec (V : ClassicalVerifier) (offset bank context : Str → Str) : Prop :=
  ∀ lam C tape tr (perm : Str) (roster : List Str),
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let first := (offset x).length
    let view := V.view x tape tr
    offset x = unary first → bank view = tup [perm,tup roster] →
    context view = tup [preparationJobsCode (protocolPreparationJobs lam C),unary (4^depth),unary (7^v),
      tup roster,perm,tup ((protocolDistillationOrderTable lam C first tape).map fun bit => [bit])]

def ProtocolFourRosterRouteSpec (V : ClassicalVerifier) (send fourSend check fourCheck : Str → Str) : Prop :=
  ∀ lam C tape tr i, let x := commonInput lam C
    let view := V.view x tape tr
    let r := protocolFourDistillationRounds lam C
    (i < r → send (tup [view,unary i]) = fourSend (tup [view,unary i])) ∧
    check (tup [view,unary i]) = if i < r then fourCheck (tup [view,unary i]) else [true]

/-- The terminal callback uses the original selected record and its
literal padded program on the original surviving leaf. -/
def ProtocolFourTerminalCallbacks (context bounds terminalSend terminalCommand : Str → Str) : Prop :=
  (∀ (W : ClassicalVerifier) (x tape : Str) (tr : Transcript)
    (depth v ambient gates reports : ℕ) (jobs : List PreparationTreeKind) (roster : List Str) (perm order : Str)
    (i : Fin (gadgetTerminalJobIndices jobs).length),
    let view := W.view x tape tr
    let job := (gadgetTerminalJobIndices jobs)[i]
    ∀ h : job < roster.length,
      context view = tup [preparationJobsCode jobs,unary (4^depth),unary (7^v),tup roster,perm,order] →
      bounds x = tup [unary ambient,unary gates,unary reports] →
      terminalSend (tup [view,unary i.val]) =
        terminalCommand (tup [unary ambient,unary gates,unary reports,unary (7^v),roster[job]'h])) ∧
  (∀ {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
    (L : PreparationLeafPlacement .cnotPair v base ambient sourceRounds plans)
    (keys : List Str) (hFirst : 0 < L.selected.length) (gates reports : ℕ),
    2*(3*7^v) ≤ gates →
    let copies := mbqcVerifierCopies 0 0 sourceRounds plans
    let selected := preparationSelectedRunBank .cnotPair v base L.first copies keys L.selected
    terminalCommand (tup [unary ambient,unary gates,unary reports,unary (7^v),tup selected]) =
      gadgetTerminalProgram v (gadgetTerminalFirstLeaf L hFirst) gates reports)

def ProtocolFourTerminalRoute (V : ClassicalVerifier) (send terminalSend : Str → Str) : Prop :=
  ∀ lam C tape tr i, let x := commonInput lam C
    let view := V.view x tape tr
    let first := protocolFourDistillationRounds lam C
    send (tup [view,unary (first+i)]) = terminalSend (tup [view,unary i])

/-- The original Four controls retained by the larger Section 10 and
Section 11 actors, on the same verifier tape and preparation prover. -/
def ProtocolOriginalFourSuffix (front V : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (offset bank : Str → Str) : Prop :=
  ∃ reveal context bounds send check fourSend fourCheck terminalSend terminalCommand : Str → Str,
    ProtocolFourTypedCallbacks front context bounds fourSend fourCheck ∧
    ProtocolFourStageState front V reveal send check ∧
    ProtocolFourRosterRouteSpec V send fourSend check fourCheck ∧
    ProtocolFourTerminalCallbacks context bounds terminalSend terminalCommand ∧
    ProtocolFourTerminalRoute V send terminalSend ∧
    ProtocolFourRosterContextSpec V offset bank context ∧
    ProtocolSharedEvalFits V Pprep ∧
    (∀ lam C, let x := commonInput lam C
      V.rounds x = front.rounds x+1+protocolFourAndGadgetRounds lam C ∧
      (Pprep lam C).steps.length = front.rounds x ∧
      bounds x = tup [unary (Pprep lam C).n,unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)]) ∧
    (∀ lam C tape, let x := commonInput lam C
      reveal (tup [x,tape]) = protocolPreparationReveal lam C (offset x).length tape)

/-- The original routing switches from Four replies to the terminal
CNOT commands at the exact public roster clock. -/
theorem protocolFourRoute_of_dispatch {V : ClassicalVerifier} {send fourSend terminalSend check fourCheck : Str → Str}
    (h : ∀ lam C tape tr i, let x := commonInput lam C
      let view := V.view x tape tr
      let r := protocolFourDistillationRounds lam C
      send (tup [view,unary i]) = (if i < r then fourSend (tup [view,unary i]) else terminalSend (tup [view,unary (i-r)])) ∧
      check (tup [view,unary i]) = (if i < r then fourCheck (tup [view,unary i]) else [true])) :
    ProtocolFourRosterRouteSpec V send fourSend check fourCheck ∧ ProtocolFourTerminalRoute V send terminalSend := by
  constructor
  · intro lam C tape tr i x view r
    obtain ⟨hSend,hCheck⟩ := h lam C tape tr i
    exact ⟨fun hi => hSend.trans (if_pos hi),hCheck⟩
  · intro lam C tape tr i x view r
    have hs := (h lam C tape tr (r+i)).1
    change send (tup [view,unary (r+i)]) =
      (if r+i < r then fourSend (tup [view,unary (r+i)]) else terminalSend (tup [view,unary (r+i-r)])) at hs
    rw [if_neg (by omega),Nat.add_sub_cancel_left] at hs
    exact hs

end QSampVerif.HNTest.NativeMeasurement
