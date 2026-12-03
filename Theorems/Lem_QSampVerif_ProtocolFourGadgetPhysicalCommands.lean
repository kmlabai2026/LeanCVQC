import Theorems.Lem_QSampVerif_ProtocolFourDistillationRosterCommand
import Theorems.Lem_QSampVerif_ProtocolGadgetTerminalRoster
import Theorems.Lem_QSampVerif_NativeSharedAdaptiveRecords

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeEvalProgram

/-- The physical circuit placed at an original four-ary node fits the
same Eval bank used in the later CCZ and target stages. -/
theorem Distillation.FourTreeNode.program_hasNativeCircuit {depth width ambient : ℕ} (node : FourTreeNode depth)
    (pattern : Fin width → Bool) (leaves : Fin (4^depth) × Fin width ↪ Fin ambient)
    (gates reports : ℕ) (hGate : 6*width ≤ gates) (hReport : 3*width ≤ reports) :
    ∃ cmd : SharedEvalCommand ambient gates, cmd.circuit.outW.length ≤ reports ∧
      node.program pattern leaves gates reports = NativeProgramEncoding.evalProgram ambient gates reports cmd.circuit cmd.dataFits := by
  have h := nativeDistillationRound_bounds pattern (node.placement leaves)
  let E := node.evalCircuit pattern leaves
  have hG : E.circ.flatten.length ≤ gates := h.1.trans hGate
  have hR : E.outW.length ≤ reports := h.2.le.trans hReport
  exact ⟨⟨E,le_rfl,hG⟩,hR,rfl⟩

/-- The terminal CNOT correction always fits, and its physical
measurement list is empty before the public reply padding. -/
theorem gadgetTerminalProgram_hasNativeCircuit {ambient : ℕ} (v : ℕ)
    (place : Fin (PreparationTreeKind.cnotPair.resourceRows v) ↪ Fin ambient)
    (gates reports : ℕ) (hGate : 2*(3*7^v) ≤ gates) :
    ∃ cmd : SharedEvalCommand ambient gates, cmd.circuit.outW.length = 0 ∧
      gadgetTerminalProgram v place gates reports = NativeProgramEncoding.evalProgram ambient gates reports cmd.circuit cmd.dataFits := by
  let E := gadgetTerminalEval v place
  have hG : E.circ.flatten.length ≤ gates := (gadgetTerminalCircuit_gateCount v place).trans_le hGate
  exact ⟨⟨E,le_rfl,hG⟩,rfl,rfl⟩

/-- The exact accepted four-ary roster supplies an ordinary circuit
certificate for each original command. -/
theorem fourDistillationRosterCircuit_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (v depth bits base ambient sourceRounds gates reports round : ℕ)
      (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
      (_hLen : jobs.length = tapes.length)
      (_hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
      (_hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
        MBQCVerifierCopy.terminalRounds).sum ≤ keys.length),
      round < (fourPreparationJobIndices jobs).length*distillationRounds depth →
      (∀ k ∈ jobs,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports) →
      let copies := mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)
      let reveals := preparationRosterRevealRows v depth bits π jobs tapes
      let roster := preparationSelectedRosterBank v base jobs reveals copies keys
      ∃ cmd : SharedEvalCommand ambient gates, cmd.circuit.outW.length ≤ reports ∧
        f (tup [preparationJobsCode jobs,unary (4^depth),unary round,unary (7^v),unary ambient,
          unary gates,unary reports,tup roster]) =
            NativeProgramEncoding.evalProgram ambient gates reports cmd.circuit cmd.dataFits := by
  obtain ⟨f,hf,h⟩ := fourDistillationRosterCommand_polytime
  refine ⟨f,hf,?_⟩
  intro v depth bits base ambient sourceRounds gates reports round π jobs tapes keys hLen hData hKeys hRange hCap copies reveals roster
  let a := fourDistillationRoundAddress jobs depth round
  obtain ⟨hJob,hKind,hNode⟩ := fourDistillationRoundAddress_valid jobs depth round hRange
  let j : Fin jobs.length := ⟨a.1,hJob⟩
  let i : Fin (fourTreeNodeOrder depth).length := ⟨a.2,hNode⟩
  let k := jobs[j]
  let L := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys j
  have hk : k ≠ .ccz := by
    change jobs.getD a.1 .ccz ≠ .ccz at hKind
    rw [List.getD_eq_getElem _ _ j.isLt] at hKind
    exact hKind
  have hLeaves : L.selected.length = 4^depth :=
    (preparationRosterLeafPlacement_count v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys j).trans
      (k.realCopies_of_four depth hk)
  have ⟨hg,hr⟩ := hCap k (List.getElem_mem j.isLt)
  obtain ⟨cmd,hRead,hEmit⟩ := ((fourTreeNodeOrder depth)[i]).program_hasNativeCircuit (k.distillationOrientation v)
    (L.fourPlacement hLeaves) gates reports hg hr
  have hAt := h v depth bits base ambient sourceRounds gates reports round π jobs tapes keys hLen hData hKeys j i hRange rfl hg hr
  exact ⟨cmd,hRead,hAt.trans hEmit⟩

end QSampVerif
