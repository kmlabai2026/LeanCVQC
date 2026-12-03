import Theorems.Lem_QSampVerif_ProtocolTargetLiveTrajectory

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation

private theorem targetZeroRows (v : ℕ) : PreparationTreeKind.zero.resourceRows v = 3*7^v := by
  simp [PreparationTreeKind.resourceRows,PreparationTreeKind.logicalWires]

/-- The initialized logical work wires each use the first selected leaf
of their original zero job in public order. -/
def targetInitialPreparedAddress (v depth lam : ℕ) (C : TargetCircuit)
    (q : Fin (ambientWidth C.n (targetTicketBits lam C))) (j : Fin (3*7^v)) :
    PreparedRosterAddress v depth (protocolPreparationJobs lam C) := by
  let jobs := protocolPreparationJobs lam C
  have h := List.getElem?_eq_some_iff.mp (targetInitialRosterJob lam C q)
  let ordinal : Fin jobs.length := ⟨q.val,h.choose⟩
  have hk : jobs[ordinal] = .zero := h.choose_spec
  refine ⟨ordinal,⟨0,?_⟩,Fin.cast ((targetZeroRows v).symm.trans (congrArg (fun k => k.resourceRows v) hk.symm)) j⟩
  rw [hk]
  exact pow_pos (by decide : 0 < PreparationTreeKind.zero.arity) _

theorem targetInitialPreparedAddress_job (v depth lam : ℕ) (C : TargetCircuit)
    (q : Fin (ambientWidth C.n (targetTicketBits lam C))) (j : Fin (3*7^v)) :
    (targetInitialPreparedAddress v depth lam C q j).1.val = q.val := rfl

/-- The starting live geometry contains exactly the initialized zero
packets, all before the first compiled instruction's roster interval. -/
def targetInitialLiveGeometry (v depth lam : ℕ) (C : TargetCircuit) :
    LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C)) (targetInstructionRosterBase lam C 0)
      (protocolPreparationJobs lam C) := by
  refine ⟨⟨fun p => targetInitialPreparedAddress v depth lam C p.1 p.2,?_⟩,?_⟩
  · rintro ⟨a,j⟩ ⟨b,k⟩ he
    have hab : a = b := Fin.ext (congrArg (fun p : PreparedRosterAddress v depth (protocolPreparationJobs lam C) => p.1.val) he)
    subst b
    exact Prod.ext rfl (Fin.ext (congrArg (fun p : PreparedRosterAddress v depth (protocolPreparationJobs lam C) => p.2.2.val) he))
  · intro i j
    change i.val < targetInstructionRosterBase lam C 0
    simpa only [targetInstructionRosterBase,List.take_zero,List.flatMap_nil,List.length_nil,Nat.add_zero] using i.isLt

/-- The independently checked global accepted chart selects exactly the
physical packet emitted by the original zero row compiler. -/
theorem targetInitialPreparedAddress_wire (v depth bits base ambient sourceRounds lam : ℕ) (C : TargetCircuit)
    (π : Equiv.Perm (Fin (3*7^v))) (tapes keys : List Str)
    (hLen : (protocolPreparationJobs lam C).length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π (protocolPreparationJobs lam C) tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π (protocolPreparationJobs lam C) tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length)
    (q : Fin (ambientWidth C.n (targetTicketBits lam C))) (j : Fin (3*7^v)) :
    let jobs := protocolPreparationJobs lam C
    let addr := targetInitialPreparedAddress v depth lam C q j
    let L := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys addr.1
    let hk : jobs[addr.1] = .zero := (List.getElem?_eq_some_iff.mp (targetInitialRosterJob lam C q)).choose_spec
    let zero : PreparationLeafPlacement .zero v base ambient sourceRounds (preparationRosterPlans v depth bits π jobs tapes) := hk ▸ L
    ∀ (hLeaf : 0 < zero.selected.length),
      preparationRosterWirePlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys addr =
        preparationLeafPacket zero ⟨0,hLeaf⟩ ⟨0,by decide⟩ j := by
  intro jobs addr L hk zero hLeaf
  let row := Fin.cast ((targetZeroRows v).symm.trans (congrArg (fun k => k.resourceRows v) hk.symm)) j
  have hWire : preparationRosterWirePlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys addr =
      L.wire ⟨0,by
        rw [show L.selected.length = jobs[addr.1].realCopies depth from
          preparationRosterLeafPlacement_count v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys addr.1]
        rw [hk]
        exact pow_pos (by decide : 0 < PreparationTreeKind.zero.arity) _⟩ row := by
    rfl
  rw [hWire]
  have eq (k : PreparationTreeKind) (h : k = .zero)
      (A : PreparationLeafPlacement k v base ambient sourceRounds (preparationRosterPlans v depth bits π jobs tapes))
      (ha : 0 < A.selected.length) (hb : 0 < (h ▸ A : PreparationLeafPlacement .zero v base ambient sourceRounds
        (preparationRosterPlans v depth bits π jobs tapes)).selected.length) :
      A.wire ⟨0,ha⟩ (Fin.cast ((targetZeroRows v).symm.trans (congrArg (fun k => k.resourceRows v) h.symm)) j) =
      preparationLeafPacket (h ▸ A : PreparationLeafPlacement .zero v base ambient sourceRounds
        (preparationRosterPlans v depth bits π jobs tapes)) ⟨0,hb⟩ ⟨0,by decide⟩ j := by
    cases h
    change A.wire ⟨0,ha⟩ (Fin.cast _ j) = A.wire ⟨0,hb⟩ (finProdFinEquiv (⟨0,by decide⟩,j))
    apply congrArg (A.wire ⟨0,ha⟩)
    apply Fin.ext
    change j.val = j.val+(3*7^v)*0
    simp
  exact eq _ hk L _ hLeaf

end QSampVerif
