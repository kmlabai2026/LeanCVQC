import Theorems.Lem_QSampVerif_ProtocolTargetActiveResourceWires
import Theorems.Lem_QSampVerif_ProtocolTargetRootedChart

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode TriorthogonalCCZ
open CCZInjection Distillation
attribute [local irreducible] protocolScale

/-- Freeze the resource for a compiled CCZ from the original accepted
Section 10 typed chart. Its support lies in that gate's roster interval
in the global layout used by every other instruction. -/
theorem targetFrozenCCZResource_spec {ambient lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length)
    (operand : Fin 3 ↪ Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .ccz (operand 0) (operand 1) (operand 2)) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let jobs := protocolPreparationJobs lam C
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C), R.roster = B.roster →
    ∀ (hDepth : 0 < depth) (s : NativeCCZKeyState v) (order : Fin 3 → Bool),
      let k := targetCCZRootOrdinal lam C i.val
      let hk : k < (cczRootJobIndices R.jobs).length := (List.getElem?_eq_some_iff.mp
        (hJobs.symm ▸ targetCCZRootOrdinal_at lam C i operand hGate)).choose
      let root := R.rootAt ⟨k,hk⟩
      let P := root.layout
      let first := k*cczDistillationNodes depth
      ∃ (bank : TargetCCZAuxiliaryBank v root.before.length depth P.roster) (resource : QState ambient),
        resource = targetFrozenCCZResource P hDepth root.keyDigits first s R.π order bank ∧
        (∀ w ∈ targetFrozenCCZWires P hDepth first s, ∃ a : PreparedRosterAddress v depth jobs,
          targetInstructionRosterBase lam C i.val ≤ a.1.val ∧
          a.1.val < targetInstructionRosterBase lam C (i.val+1) ∧ B.place a = w) ∧
        ∀ x y : Qubits ambient,
          (∀ a : PreparedRosterAddress v depth jobs,
            targetInstructionRosterBase lam C i.val ≤ a.1.val →
            a.1.val < targetInstructionRosterBase lam C (i.val+1) → x (B.place a) = y (B.place a)) →
          resource x = resource y := by
  intro μ v depth jobs B R hJobs hRoster hDepth s order k hk root P first
  obtain ⟨bank,_⟩ := P.targetAuxiliaryBank_exists root.keyDigits
  let resource := targetFrozenCCZResource P hDepth root.keyDigits first s R.π order bank
  have hIndex : (cczRootJobIndices R.jobs)[k] = targetInstructionRosterBase lam C i.val := by
    have h : (cczRootJobIndices R.jobs)[k]? = some (targetInstructionRosterBase lam C i.val) := by
      rw [hJobs]
      exact targetCCZRootOrdinal_at lam C i operand hGate
    rwa [List.getElem?_eq_getElem hk,Option.some.injEq] at h
  let actual := cczGlobalJobs depth root.before root.after
  have hOriginal : jobs = actual := hJobs.symm.trans root.jobsEq
  have hBefore : targetInstructionRosterBase lam C i.val = root.before.length := hIndex.symm.trans root.prefixLength.symm
  have hAfter : targetInstructionRosterBase lam C (i.val+1) =
      root.before.length+(gatePreparationJobs (cczDistillationNodes depth) true).length := by
    rw [targetInstructionRosterBase_succ,hGate,PhysicalEmitter.gateTag,hBefore]
  have hBank : B.roster = P.roster := hRoster.symm.trans root.rosterEq.symm
  let global := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
    actual P.tapes P.keys P.tapes_length P.dataFits P.keysFit
  have hPlace (p : PreparedRosterAddress v depth jobs) :
      B.place p = global (transportPreparedRosterAddress hOriginal p) :=
    preparationRosterWire_transport v depth ambient hOriginal B.bits B.base B.sourceRounds P.bits P.base P.sourceRounds
      B.perm P.π B.tapes B.keys P.tapes P.keys B.tapesLength P.tapes_length B.dataFits P.dataFits B.keysFit P.keysFit hBank p
  refine ⟨bank,resource,rfl,?_,?_⟩
  · intro w hw
    obtain ⟨p,hp,hp',hw⟩ := targetFrozenCCZWires_between P hDepth first s w hw
    let a := (transportPreparedRosterAddress hOriginal).symm p
    have hEq : transportPreparedRosterAddress hOriginal a = p := (transportPreparedRosterAddress hOriginal).apply_symm_apply _
    have hJob : p.1.val = a.1.val := by rw [← hEq,transportPreparedRosterAddress_job]
    exact ⟨a,by rw [hBefore,← hJob]; exact hp,by rw [hAfter,← hJob]; exact hp',
      (hPlace a).trans (by rw [hEq]; exact hw)⟩
  intro x y hAgree
  apply targetFrozenCCZResource_between
  intro p hp hp'
  let a := (transportPreparedRosterAddress hOriginal).symm p
  have hEq : transportPreparedRosterAddress hOriginal a = p := (transportPreparedRosterAddress hOriginal).apply_symm_apply _
  have hJob : p.1.val = a.1.val := by rw [← hEq,transportPreparedRosterAddress_job]
  have hX := hAgree a (by rw [hBefore,← hJob]; exact hp) (by rw [hAfter,← hJob]; exact hp')
  rwa [hPlace a,hEq] at hX

end QSampVerif
