import Theorems.Lem_QSampVerif_ProtocolFourPlainResource
import Theorems.Lem_QSampVerif_ProtocolTerminalKeyReplay

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.PreparationLeafPlacement

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation MBQCPadWord NativeFixedTranscript PauliBinary
open HNTest.RSPMBQCSharedReplay PreparationTreeKind
open scoped Classical Matrix

noncomputable section

variable {k : PreparationTreeKind} {v base ambient start : ℕ} {plans : List MBQCCopyPlan}
  (L : PreparationLeafPlacement k v base ambient start plans)

/-- The exact authenticated state of each originally selected MBQC leaf
uses the same two Pauli digits as the serialized bank consumed by the
native four-ary verifier. -/
theorem terminalResourceState_distillationBank (initialKeys : List MBQCPadWord.Key) (mask : Str)
    (V : ClassicalVerifier) (input : Str) (reports : Transcript) (a : Fin L.selected.length)
    (order : Bool) (π : Equiv.Perm (Fin (3*7^v))) :
    let copies := mbqcVerifierCopies 0 0 start plans
    let words := (List.range (copies.map MBQCVerifierCopy.terminalRounds).sum).map
      (mbqcTerminalKeyAt (start+mbqcPlanEdgeRounds plans) copies initialKeys mask V input reports)
    let parsed := terminalDistillationLeaves (n := k.resourceRows v) (L.distillationBank words) a.val
    let j := L.compactCopyIndex a
    let digits (r : Fin (k.physicalWires v+2)) := (replay plans start initialKeys mask V input reports j).outputKey
      (dimensions plans)[j].2 r.val
    ∀ x : Fin (k.resourceRows v) → ZMod 2,
      k.terminalResourceState v order π digits (bitsEquiv _ x) =
        (wordPadMatrix parsed *ᵥ k.plainResourceColumn v order π) x := by
  intro copies words parsed j digits x
  have hPad :
      parsed = (terminalFrameX digits ∘ k.resourceEmbedding v,terminalFrameZ digits ∘ k.resourceEmbedding v) := by
    apply Prod.ext <;> funext q
    · exact congrArg Prod.fst (L.distillationBank_terminalKey initialKeys mask V input reports a q)
    · exact congrArg Prod.snd (L.distillationBank_terminalKey initialKeys mask V input reports a q)
  rw [hPad]
  exact k.terminalResourceState_wordPad v order π digits x

end

end QSampVerif.PreparationLeafPlacement
