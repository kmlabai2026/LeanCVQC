import Theorems.Lem_QSampVerif_ProtocolFourRosterCommands
import Theorems.Lem_QSampVerif_ProtocolGadgetTerminalHonest

set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 3000000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeRoundSerializer NativeProgramEncoding
open Distillation NativeFixedTranscript QSampVerif.NativeEvalProgram
open scoped Classical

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

namespace FourRosterReplay

variable {v depth bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)

noncomputable def gadgetLeaves (i : Fin (gadgetTerminalJobIndices jobs).length) :
    PreparationLeafPlacement .cnotPair v base ambient sourceRounds (preparationRosterPlans v depth bits π jobs tapes) :=
  preparationRosterGadgetPlacement v depth bits base ambient sourceRounds π jobs tapes keys R.rows R.fits R.keyCount i

theorem gadgetLeaves_nonempty (i : Fin (gadgetTerminalJobIndices jobs).length) : 0 < (R.gadgetLeaves i).selected.length := by
  have h := (preparationRosterGadgetPlacement_record v depth bits base ambient sourceRounds π jobs tapes keys R.rows R.fits R.keyCount i).1
  change (R.gadgetLeaves i).selected.length = 4^depth at h
  rw [h]
  positivity

noncomputable def gadgetPlace (i : Fin (gadgetTerminalJobIndices jobs).length) :
    Fin (PreparationTreeKind.cnotPair.resourceRows v) ↪ Fin ambient :=
  gadgetTerminalFirstLeaf (R.gadgetLeaves i) (R.gadgetLeaves_nonempty i)

noncomputable def gadgetSharedRecord (i : Fin (gadgetTerminalJobIndices jobs).length) (hg : 2*(3*7^v) ≤ gates) :
    SharedEvalRecord ambient gates reports :=
  ⟨gadgetTerminalEval v (R.gadgetPlace i),le_rfl,(gadgetTerminalCircuit_gateCount v _).trans_le hg,fun _ => false⟩

/-- The original typed terminal callback runs the CNOT decoration on the
same surviving root wires as the native evaluator record. -/
theorem terminalSend_eq {V : ClassicalVerifier} {context bounds terminalSend terminalCommand : Str → Str}
    (hCallbacks : ProtocolFourTerminalCallbacks context bounds terminalSend terminalCommand)
    (x tape : Str) (tr : Transcript) (i : Fin (gadgetTerminalJobIndices jobs).length)
    (hContext : context (V.view x tape tr) = contextWord v depth bits base sourceRounds π jobs tapes keys)
    (hBounds : bounds x = tup [unary ambient,unary gates,unary reports]) (hg : 2*(3*7^v) ≤ gates) :
    terminalSend (tup [V.view x tape tr,unary i.val]) = gadgetTerminalProgram v (R.gadgetPlace i) gates reports := by
  let bank := roster v depth bits base sourceRounds π jobs tapes keys
  let j := (gadgetTerminalJobIndices jobs)[i]
  let L := R.gadgetLeaves i
  let plans := preparationRosterPlans v depth bits π jobs tapes
  let copies := mbqcVerifierCopies 0 0 sourceRounds plans
  have hAt : j < bank.length := by
    simp only [bank,roster,preparationSelectedRosterBank,List.length_map,List.length_range]
    exact (gadgetTerminalJobIndices_valid jobs j (List.getElem_mem i.isLt)).1
  have hRecord : bank[j]'hAt = tup (preparationSelectedRunBank .cnotPair v base L.first copies keys L.selected) :=
    Option.some.inj ((List.getElem?_eq_getElem hAt).symm.trans
      (preparationRosterGadgetPlacement_record v depth bits base ambient sourceRounds π jobs tapes keys R.rows R.fits R.keyCount i).2)
  calc
    _ = terminalCommand (tup [unary ambient,unary gates,unary reports,unary (7^v),bank[j]'hAt]) :=
      hCallbacks.1 V x tape tr depth v ambient gates reports jobs bank (wireList (List.ofFn π))
        (tup ((secrets tapes).map fun bit => [bit])) i hAt hContext hBounds
    _ = _ := by rw [hRecord]; exact hCallbacks.2 L keys (R.gadgetLeaves_nonempty i) gates reports hg

end FourRosterReplay

end QSampVerif.HNTest.NativeMeasurement
