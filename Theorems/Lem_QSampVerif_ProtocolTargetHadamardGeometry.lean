import Theorems.Lem_QSampVerif_ProtocolTargetLiveTrajectory
import Theorems.Lem_QSampVerif_ProtocolTargetPhysicalCommands

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode

/-- The two physical H resource packets are the original first selected
copy's two endpoints in the roster job of the compiled H instruction. -/
def targetHadamardResourceAddress (v depth lam : ℕ) (C : TargetCircuit)
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q) :
    Fin 2 × Fin (3*7^v) ↪ PreparedRosterAddress v depth (protocolPreparationJobs lam C) := by
  let jobs := protocolPreparationJobs lam C
  have hJob := List.getElem?_eq_some_iff.mp (targetHadamardRosterJob lam C i q hGate)
  let ordinal : Fin jobs.length := ⟨targetInstructionRosterBase lam C i.val,hJob.choose⟩
  have hk : jobs[ordinal] = .hadamard := hJob.choose_spec
  have hLen : 2*(3*7^v) = jobs[ordinal].resourceRows v := by
    rw [hk]
    rfl
  let resource (p : Fin 2 × Fin (3*7^v)) : PreparedRosterAddress v depth jobs :=
    ⟨ordinal,⟨0,by rw [hk]; exact pow_pos (by decide : 0 < PreparationTreeKind.hadamard.arity) _⟩,
      Fin.cast hLen (finProdFinEquiv p)⟩
  refine ⟨resource,fun a b he => finProdFinEquiv.injective (Fin.ext ?_)⟩
  exact congrArg (fun p : PreparedRosterAddress v depth jobs => p.2.2.val) he

theorem targetHadamardResourceAddress_job (v depth lam : ℕ) (C : TargetCircuit)
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q) (r : Fin 2) (j : Fin (3*7^v)) :
    (targetHadamardResourceAddress v depth lam C i q hGate (r,j)).1.val = targetInstructionRosterBase lam C i.val := rfl

/-- The addresses used by the H read and replacement agree with the
original accepted preparation compiler, in both packet orders. -/
theorem targetHadamardResourceAddress_wire (v depth bits base ambient sourceRounds lam : ℕ) (C : TargetCircuit)
    (π : Equiv.Perm (Fin (3*7^v))) (tapes keys : List Str)
    (hLen : (protocolPreparationJobs lam C).length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π (protocolPreparationJobs lam C) tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π (protocolPreparationJobs lam C) tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length)
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q) (r : Fin 2) (j : Fin (3*7^v)) :
    let jobs := protocolPreparationJobs lam C
    let addr := targetHadamardResourceAddress v depth lam C i q hGate (r,j)
    let L := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys addr.1
    let hk : jobs[addr.1] = .hadamard := (List.getElem?_eq_some_iff.mp (targetHadamardRosterJob lam C i q hGate)).choose_spec
    let H : PreparationLeafPlacement .hadamard v base ambient sourceRounds (preparationRosterPlans v depth bits π jobs tapes) := hk ▸ L
    ∀ hLeaf : 0 < H.selected.length,
      preparationRosterWirePlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys addr =
        preparationLeafPacket H ⟨0,hLeaf⟩ r j := by
  intro jobs addr L hk H hLeaf
  let row := Fin.cast (congrArg (fun k => k.resourceRows v) hk.symm) (finProdFinEquiv (r,j))
  have hWire : preparationRosterWirePlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys addr =
      L.wire ⟨0,by
        rw [show L.selected.length = jobs[addr.1].realCopies depth from
          preparationRosterLeafPlacement_count v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys addr.1]
        rw [hk]
        exact pow_pos (by decide : 0 < PreparationTreeKind.hadamard.arity) _⟩ row := rfl
  rw [hWire]
  have hAt (k : PreparationTreeKind) (h : k = .hadamard)
      (A : PreparationLeafPlacement k v base ambient sourceRounds (preparationRosterPlans v depth bits π jobs tapes))
      (ha : 0 < A.selected.length) (hb : 0 < (h ▸ A : PreparationLeafPlacement .hadamard v base ambient sourceRounds
        (preparationRosterPlans v depth bits π jobs tapes)).selected.length) :
      A.wire ⟨0,ha⟩ (Fin.cast (congrArg (fun k => k.resourceRows v) h.symm) (finProdFinEquiv (r,j))) =
      preparationLeafPacket (h ▸ A : PreparationLeafPlacement .hadamard v base ambient sourceRounds
        (preparationRosterPlans v depth bits π jobs tapes)) ⟨0,hb⟩ r j := by
    cases h
    rfl
  exact hAt _ hk L _ hLeaf

/-- At a literal H instruction its packet Bell read puts the current
data first, and the original first H endpoint second. -/
noncomputable def targetHadamardLiveAddress {v depth lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q)
    (live : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C)) :
    Fin 2 × Fin (3*7^v) ↪ PreparedRosterAddress v depth (protocolPreparationJobs lam C) := by
  let E : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
  let resource := targetHadamardResourceAddress v depth lam C i q hGate
  let addr (a : (Fin 1 ⊕ Fin 1) × Fin (3*7^v)) :=
    match a.1 with
    | .inl _ => live.place (q,a.2)
    | .inr _ => resource (0,a.2)
  have hi : Function.Injective addr := by
    rintro ⟨a,j⟩ ⟨b,k⟩ h
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have he := live.place.injective h
        exact Prod.ext (congrArg Sum.inl (Subsingleton.elim a b)) (congrArg (fun p => p.2) he)
      | inr _ =>
        have hOld := live.earlier q j
        have he := congrArg (fun p : PreparedRosterAddress v depth (protocolPreparationJobs lam C) => p.1.val) h
        change (live.place (q,j)).1.val = (resource (0,k)).1.val at he
        rw [targetHadamardResourceAddress_job] at he
        omega
    | inr a =>
      cases b with
      | inl _ =>
        have hOld := live.earlier q k
        have he := congrArg (fun p : PreparedRosterAddress v depth (protocolPreparationJobs lam C) => p.1.val) h
        change (resource (0,j)).1.val = (live.place (q,k)).1.val at he
        rw [targetHadamardResourceAddress_job] at he
        omega
      | inr b =>
        have he := resource.injective h
        exact Prod.ext (congrArg Sum.inr (Subsingleton.elim a b)) (congrArg (fun p => p.2) he)
  exact (E.symm.toEmbedding.prodMap (Function.Embedding.refl _)).trans ⟨addr,hi⟩

theorem targetHadamardLiveAddress_data {v depth lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q)
    (live : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C)) (j : Fin (3*7^v)) :
    targetHadamardLiveAddress i q hGate live (0,j) = live.place (q,j) := rfl

theorem targetHadamardLiveAddress_resource {v depth lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q)
    (live : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C)) (j : Fin (3*7^v)) :
    targetHadamardLiveAddress i q hGate live (1,j) = targetHadamardResourceAddress v depth lam C i q hGate (0,j) := rfl

/-- Replace the H operand by the second original H resource endpoint
with its newly decoded frame. The successful row is in the same
chronological live chart as the upcoming instructions. -/
theorem targetHadamardLiveGeometry_update {v depth lam ambient cut : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q)
    (live : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (old : Fin (ambientWidth C.n (targetTicketBits lam C)) → Pad (Positions v)) (key : Pad (Positions v))
    (hCut : targetInstructionRosterBase lam C i.val < cut) :
    let operand : Fin 1 ↪ Fin (ambientWidth C.n (targetTicketBits lam C)) := ⟨fun _ => q,fun a b _ => Subsingleton.elim a b⟩
    let resource := targetHadamardResourceAddress v depth lam C i q hGate
    ∃ next : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C)) cut (protocolPreparationJobs lam C),
      (live.rows global old).set q.val (targetLivePacket (fun j => global (resource (1,j))) key) =
        next.rows global (LivePreparedRoster.replaceKeys operand old fun _ => key) := by
  intro operand resource
  let second : Fin 1 ↪ Fin 2 := ⟨fun _ => 1,fun a b _ => Subsingleton.elim a b⟩
  let fresh := (second.prodMap (Function.Embedding.refl _)).trans resource
  have hFresh (p : Fin 1 × Fin (3*7^v)) :
      targetInstructionRosterBase lam C i.val ≤ (fresh p).1.val ∧ (fresh p).1.val < cut := by
    change targetInstructionRosterBase lam C i.val ≤ (resource (1,p.2)).1.val ∧ (resource (1,p.2)).1.val < cut
    rw [targetHadamardResourceAddress_job]
    exact ⟨le_rfl,hCut⟩
  exact ⟨live.replace operand fresh hCut.le hFresh,live.rows_replace_hadamard global operand fresh hCut.le hFresh old key⟩


/-- Read a designated logical output using exactly its current physical
packet coordinates, in the original target output order. -/
def targetTerminalLivePlacement {v depth lam ambient cut : ℕ} {C : TargetCircuit}
    (i : Fin (targetTerminalWires lam C).length)
    (live : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C)) cut (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient) :
    Fin 1 × Fin (3*7^v) ↪ Fin ambient :=
  ((⟨fun _ => (targetTerminalWires lam C)[i],fun _ _ _ => Subsingleton.elim _ _⟩ :
    Fin 1 ↪ Fin (ambientWidth C.n (targetTicketBits lam C))).prodMap (Function.Embedding.refl _)).trans
      (live.place.trans global)

theorem targetTerminalLivePlacement_row {v depth lam ambient cut : ℕ} {C : TargetCircuit}
    (i : Fin (targetTerminalWires lam C).length)
    (live : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C)) cut (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (keys : Fin (ambientWidth C.n (targetTicketBits lam C)) → Pad (Positions v)) :
    (live.rows global keys)[((targetTerminalWires lam C)[i]).val]'(by simp [LivePreparedRoster.rows]) =
      targetLivePacket (fun j => targetTerminalLivePlacement i live global (0,j)) (keys ((targetTerminalWires lam C)[i])) :=
  targetLiveRecords_at _ _ _

end QSampVerif
