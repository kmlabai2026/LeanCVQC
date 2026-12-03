import Theorems.Lem_QSampVerif_ProtocolTargetHadamardTypedStep
import Theorems.Lem_QSampVerif_ProtocolDistillationKeyBank

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout Distillation

/-- The accepted target H resource has the same two original endpoint
addresses and private rows in the literal selected record and in the
global preparation geometry. -/
theorem targetHadamardFromAcceptedRoster (v depth bits base ambient sourceRounds lam : ℕ) (C : TargetCircuit)
    (π : Equiv.Perm (Fin (3*7^v))) (tapes keys : List Str)
    (hLen : (protocolPreparationJobs lam C).length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π (protocolPreparationJobs lam C) tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π (protocolPreparationJobs lam C) tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length)
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q) :
    let jobs := protocolPreparationJobs lam C
    let plans := preparationRosterPlans v depth bits π jobs tapes
    let copies := mbqcVerifierCopies 0 0 sourceRounds plans
    let reveals := preparationRosterRevealRows v depth bits π jobs tapes
    let roster := preparationSelectedRosterBank v base jobs reveals copies keys
    let global := preparationRosterWirePlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys
    ∃ (L : PreparationLeafPlacement .hadamard v base ambient sourceRounds plans) (hLeaf : 0 < L.selected.length),
      4^depth ≤ L.selected.length ∧
      (∀ j : Fin L.selected.length, mbqcTerminalKeyIndex copies (L.copyIndex j).val 0+PreparationTreeKind.hadamard.resourceRows v ≤ keys.length) ∧
      roster[targetInstructionRosterBase lam C i.val]? = some (distillationKeyRecords (L.distillationBank keys)) ∧
      ∀ r j, preparationLeafPacket L ⟨0,hLeaf⟩ r j = global (targetHadamardResourceAddress v depth lam C i q hGate (r,j)) := by
  intro jobs plans copies reveals roster global
  let baseJob := targetInstructionRosterBase lam C i.val
  have hAt := List.getElem?_eq_some_iff.mp (targetHadamardRosterJob lam C i q hGate)
  let index : Fin jobs.length := ⟨baseJob,hAt.choose⟩
  have hk : jobs[index] = .hadamard := hAt.choose_spec
  let source := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys index
  let L : PreparationLeafPlacement .hadamard v base ambient sourceRounds plans := hk ▸ source
  have hCast (k : PreparationTreeKind) (h : k = .hadamard)
      (A : PreparationLeafPlacement k v base ambient sourceRounds plans) :
      let H : PreparationLeafPlacement .hadamard v base ambient sourceRounds plans := h ▸ A
      H.selected.length = A.selected.length ∧
      (∀ j : Fin A.selected.length, mbqcTerminalKeyIndex copies (A.copyIndex j).val 0+k.resourceRows v ≤ keys.length) →
      (∀ j : Fin H.selected.length, mbqcTerminalKeyIndex copies (H.copyIndex j).val 0+PreparationTreeKind.hadamard.resourceRows v ≤ keys.length) ∧
      tup (preparationSelectedRunBank k v base A.first copies keys A.selected) =
        distillationKeyRecords (H.distillationBank keys) := by
    cases h
    intro H hw
    exact ⟨hw.2,(H.distillationBank_encode keys).symm⟩
  have hCount (k : PreparationTreeKind) (h : k = .hadamard)
      (A : PreparationLeafPlacement k v base ambient sourceRounds plans) :
      (h ▸ A : PreparationLeafPlacement .hadamard v base ambient sourceRounds plans).selected.length = A.selected.length := by
    cases h
    rfl
  have hFit : 4^depth ≤ L.selected.length := by
    rw [show L.selected.length = source.selected.length from hCount _ hk source,
      show source.selected.length = jobs[index].realCopies depth from
        preparationRosterLeafPlacement_count v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys index,
      hk,PreparationTreeKind.realCopies_of_four _ _ (by decide)]
  have hLeaf : 0 < L.selected.length := (by positivity : 0 < 4^depth).trans_le hFit
  obtain ⟨hWidths,hBank⟩ := hCast _ hk source
    ⟨hCount _ hk source,preparationRosterLeafPlacement_keyWidth v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys index⟩
  have hRoster : roster[baseJob]? = some (distillationKeyRecords (L.distillationBank keys)) :=
    (preparationRosterLeafPlacement_at v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys index).trans
      (congrArg some hBank)
  refine ⟨L,hLeaf,hFit,hWidths,hRoster,?_⟩
  intro r j
  exact (targetHadamardResourceAddress_wire v depth bits base ambient sourceRounds lam C π tapes keys hLen hData hKeys i q hGate r j hLeaf).symm

end QSampVerif
