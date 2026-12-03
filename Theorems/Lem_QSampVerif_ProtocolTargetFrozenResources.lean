import Theorems.Lem_QSampVerif_ProtocolTargetFrozenHadamardResource
import Theorems.Lem_QSampVerif_ProtocolTargetFrozenRoot
import Theorems.Lem_QSampVerif_ProtocolTargetResourceProduct

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 9900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode TriorthogonalCCZ
open CCZInjection Distillation
attribute [local irreducible] protocolScale

/-- The fixed resource attached to one literal compiled instruction.
Both alternatives identify its original packet addresses and its
original authenticated key record before any target feedback. -/
noncomputable def TargetFrozenResourceAt {ambient lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (_B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient),
      R.jobs = protocolPreparationJobs lam C → 0 < depth → NativeCCZKeyState v → (Fin 3 → Bool) →
      QState ambient → Set (Fin ambient) → Prop := by
  intro μ v depth B R hJobs hDepth state order resource support
  exact (∃ (q : Fin (ambientWidth C.n (targetTicketBits lam C))) (hGate : (compiledTargetWord lam C)[i] = .h q)
      (pads : RegisterKeys v 2),
    let place := (targetHadamardResourceAddress v depth lam C i q hGate).trans B.place
    support = Set.range place ∧
    (∀ x, resource x = encryptedHadamardResource v R.π (pads 0) (pads 1)
      ((ambientPacketBasis place x).1 0) ((ambientPacketBasis place x).1 1)) ∧
    let plans := preparationRosterPlans v depth B.bits B.perm (protocolPreparationJobs lam C) B.tapes
    ∀ (L : PreparationLeafPlacement .hadamard v B.base ambient B.sourceRounds plans),
      B.roster[targetInstructionRosterBase lam C i.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) →
      ∀ r : Fin 2, pads r = distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
        (L.distillationBank B.keys) 0 depth r) ∨
  (∃ (operand : Fin 3 ↪ Fin (ambientWidth C.n (targetTicketBits lam C)))
      (hGate : (compiledTargetWord lam C)[i] = .ccz (operand 0) (operand 1) (operand 2)),
    let k := targetCCZRootOrdinal lam C i.val
    let hk : k < (cczRootJobIndices R.jobs).length :=
      (List.getElem?_eq_some_iff.mp (hJobs.symm ▸ targetCCZRootOrdinal_at lam C i operand hGate)).choose
    let root := R.rootAt ⟨k,hk⟩
    let P := root.layout
    ∃ bank : TargetCCZAuxiliaryBank v root.before.length depth P.roster,
      resource = targetFrozenCCZResource P hDepth root.keyDigits (k*cczDistillationNodes depth) state R.π order bank ∧
      support = targetFrozenCCZWires P hDepth (k*cczDistillationNodes depth) state)

/-- Each wire in an immutable resource footprint belongs to the
original chronological job block for that instruction. -/
def TargetResourceWithin {v depth ambient lam : ℕ} {C : TargetCircuit}
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)) : Prop :=
  ∀ i, ∀ w ∈ support i, ∃ a : PreparedRosterAddress v depth (protocolPreparationJobs lam C),
    targetInstructionRosterBase lam C i.val ≤ a.1.val ∧
    a.1.val < targetInstructionRosterBase lam C (i.val+1) ∧ global a = w

/-- Choose the entire future target resource family and its exact
physical footprint once from the original preparation and Section 10
state. Earlier uses do not change either the columns or their support. -/
theorem targetFrozenResources_exists {ambient lam : ℕ} {C : TargetCircuit} :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C), R.roster = B.roster →
    ∀ (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (order : Fin (compiledTargetWord lam C).length → Fin 3 → Bool),
    ∃ (resources : Fin (compiledTargetWord lam C).length → QState ambient)
      (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)),
      (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state (order i) (resources i) (support i)) ∧
      TargetResourceWithin B.place support ∧
      ∀ i (x y : Qubits ambient), (∀ w ∈ support i, x w = y w) → resources i x = resources i y := by
  intro μ v depth B R hJobs hRoster hDepth state order
  have hExists (i : Fin (compiledTargetWord lam C).length) :
      ∃ (resource : QState ambient) (support : Set (Fin ambient)),
        TargetFrozenResourceAt i B R hJobs hDepth state (order i) resource support ∧
        (∀ w ∈ support, ∃ a : PreparedRosterAddress v depth (protocolPreparationJobs lam C),
          targetInstructionRosterBase lam C i.val ≤ a.1.val ∧
          a.1.val < targetInstructionRosterBase lam C (i.val+1) ∧ B.place a = w) ∧
        ∀ x y : Qubits ambient, (∀ w ∈ support, x w = y w) → resource x = resource y := by
    cases hGate : (compiledTargetWord lam C)[i] with
    | h q =>
      obtain ⟨pads,resource,hValue,hKeys,_⟩ := targetFrozenHadamardResource_spec B R.π i q hGate
      let addr := targetHadamardResourceAddress v depth lam C i q hGate
      let place := addr.trans B.place
      refine ⟨resource,Set.range place,Or.inl ⟨q,hGate,pads,rfl,hValue,hKeys⟩,?_,?_⟩
      · rintro w ⟨⟨r,j⟩,rfl⟩
        have hJob := targetHadamardResourceAddress_job v depth lam C i q hGate r j
        refine ⟨addr (r,j),hJob.ge,?_,rfl⟩
        rw [hJob,targetInstructionRosterBase_succ,hGate,PhysicalEmitter.gateTag]
        simp [gatePreparationJobs]
      · intro x y h
        rw [hValue x,hValue y]
        have hBasis : (ambientPacketBasis place x).1 = (ambientPacketBasis place y).1 := by
          funext r j
          rw [ambientPacketBasis_used,ambientPacketBasis_used]
          exact congrArg packetBit (h _ ⟨_,rfl⟩)
        rw [hBasis]
    | ccz a b c =>
      let operands : Fin 3 → Fin (ambientWidth C.n (targetTicketBits lam C)) := ![a,b,c]
      let operand := targetCCZOperandEmbedding lam C i operands hGate
      have h : (compiledTargetWord lam C)[i] = .ccz (operand 0) (operand 1) (operand 2) := hGate
      obtain ⟨bank,resource,hValue,hWires,_⟩ := targetFrozenCCZResource_spec i operand h B R hJobs hRoster hDepth state (order i)
      refine ⟨resource,_,Or.inr ⟨operand,h,bank,hValue,rfl⟩,hWires,?_⟩
      intro x y h
      rw [hValue]
      exact targetFrozenCCZResource_onWires _ _ _ _ _ _ _ bank x y h
  choose resources supports hAt hWithin hSupport using hExists
  exact ⟨resources,supports,hAt,hWithin,hSupport⟩

end QSampVerif
