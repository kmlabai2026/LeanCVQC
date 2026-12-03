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
      QState ambient → Prop := by
  intro μ v depth B R hJobs hDepth state order resource
  exact (∃ (q : Fin (ambientWidth C.n (targetTicketBits lam C))) (hGate : (compiledTargetWord lam C)[i] = .h q)
      (pads : RegisterKeys v 2),
    let place := (targetHadamardResourceAddress v depth lam C i q hGate).trans B.place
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
      resource = targetFrozenCCZResource P hDepth root.keyDigits (k*cczDistillationNodes depth) state R.π order bank)

/-- Choose the entire future target resource family once on the actual
accepted layout. The state always uses the original working bank and
no future gate depends on a prior live-table replacement. -/
theorem targetFrozenResources_exists {ambient lam : ℕ} {C : TargetCircuit} :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C), R.roster = B.roster →
    ∀ (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (order : Fin (compiledTargetWord lam C).length → Fin 3 → Bool),
    ∃ resources : Fin (compiledTargetWord lam C).length → QState ambient,
      (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state (order i) (resources i)) ∧
      ∀ i (x y : Qubits ambient),
        (∀ a : PreparedRosterAddress v depth (protocolPreparationJobs lam C),
          targetInstructionRosterBase lam C i.val ≤ a.1.val →
          a.1.val < targetInstructionRosterBase lam C (i.val+1) → x (B.place a) = y (B.place a)) →
        resources i x = resources i y := by
  intro μ v depth B R hJobs hRoster hDepth state order
  have hExists (i : Fin (compiledTargetWord lam C).length) :
      ∃ resource : QState ambient, TargetFrozenResourceAt i B R hJobs hDepth state (order i) resource ∧
        ∀ x y : Qubits ambient,
          (∀ a : PreparedRosterAddress v depth (protocolPreparationJobs lam C),
            targetInstructionRosterBase lam C i.val ≤ a.1.val →
            a.1.val < targetInstructionRosterBase lam C (i.val+1) → x (B.place a) = y (B.place a)) →
          resource x = resource y := by
    cases hGate : (compiledTargetWord lam C)[i] with
    | h q =>
      obtain ⟨pads,resource,hValue,hKeys,hSupport⟩ := targetFrozenHadamardResource_spec B R.π i q hGate
      refine ⟨resource,Or.inl ⟨q,hGate,pads,hValue,hKeys⟩,?_⟩
      intro x y hx
      apply hSupport
      intro a ha
      apply hx a ha.ge
      rw [ha,targetInstructionRosterBase_succ,hGate,PhysicalEmitter.gateTag]
      simp [gatePreparationJobs]
    | ccz a b c =>
      let operands : Fin 3 → Fin (ambientWidth C.n (targetTicketBits lam C)) := ![a,b,c]
      let operand := targetCCZOperandEmbedding lam C i operands hGate
      have h : (compiledTargetWord lam C)[i] = .ccz (operand 0) (operand 1) (operand 2) := hGate
      obtain ⟨bank,resource,hValue,hSupport⟩ := targetFrozenCCZResource_spec i operand h B R hJobs hRoster hDepth state (order i)
      exact ⟨resource,Or.inr ⟨operand,h,bank,hValue⟩,hSupport⟩
  choose resources hAt hSupport using hExists
  exact ⟨resources,hAt,hSupport⟩

end QSampVerif
