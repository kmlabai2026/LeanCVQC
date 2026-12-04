import Theorems.Lem_QSampVerif_ProtocolTargetSelectedSchedule
import Theorems.Lem_QSampVerif_ProtocolTargetCCZRootIndex

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10500

namespace QSampVerif

open QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open TriorthogonalCCZ.CCZGlobalPreparationLayout

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

private theorem targetHadamardIndex_gate {lam : ℕ} {C : TargetCircuit} (i : TargetHadamardIndex lam C) :
    ∃ q : Fin (Width lam C), (compiledTargetWord lam C)[i.val] = .h q := by
  cases h : (compiledTargetWord lam C)[i.val] with
  | h q => exact ⟨q,rfl⟩
  | ccz a b c =>
    have ht := i.2
    rw [h] at ht
    contradiction

/-- Extract the exact original initial chart, prepared H endpoints,
frozen CCZ roots and untouched target auxiliaries from the accepted
preparation layout before any target reply is processed. -/
noncomputable def TargetAcceptedLayout.selectedPhysicalInput {v depth ambient lam : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C) (run : NativeCCZRun v depth ambient)
    (hJobs : run.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v) :
    TargetSelectedPhysicalInput v lam C ambient where
  initial := (targetInitialLiveGeometry v depth lam C).place.trans B.place
  hadamard i :=
    let h := targetHadamardIndex_gate i
    (targetHadamardResourceAddress v depth lam C i.val h.choose h.choose_spec).trans B.place
  root i :=
    let k := Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobs.symm) (targetCCZRootIndexEquiv lam C i)
    targetCCZRootPlacement (run.rootAt k).layout hDepth (k.val*cczDistillationNodes depth) state
  auxiliary i :=
    let k := Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobs.symm) (targetCCZRootIndexEquiv lam C i)
    (run.rootAt k).layout.targetUseFreshPlacement

theorem TargetAcceptedLayout.selectedPhysicalInput_hadamard {v depth ambient lam : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C) (run : NativeCCZRun v depth ambient)
    (hJobs : run.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
    (i : Fin (Last lam C)) (q : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h q) :
    (B.selectedPhysicalInput run hJobs hDepth state).hadamard ⟨i,by rw [hGate]; rfl⟩ =
      (targetHadamardResourceAddress v depth lam C i q hGate).trans B.place := by
  let j : TargetHadamardIndex lam C := ⟨i,by rw [hGate]; rfl⟩
  let h := targetHadamardIndex_gate j
  have e : h.choose = q := RealInstr.h.inj (h.choose_spec.symm.trans hGate)
  change ((targetHadamardResourceAddress v depth lam C i h.choose h.choose_spec).trans B.place :
    Fin 2 × Fin (3*7^v) → Fin ambient) = _
  have hAddress (a b : Fin (Width lam C)) (ha : (compiledTargetWord lam C)[i] = .h a)
      (hb : (compiledTargetWord lam C)[i] = .h b) (he : a = b) :
      targetHadamardResourceAddress v depth lam C i a ha = targetHadamardResourceAddress v depth lam C i b hb := by
    cases he
    rfl
  rw [hAddress h.choose q h.choose_spec hGate e]

/-- The selected original frozen-root and fresh wire coordinates agree
with the layout used in the actual typed verifier request. -/
theorem TargetAcceptedLayout.selectedPhysicalInput_ccz {v depth ambient lam : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C) (run : NativeCCZRun v depth ambient)
    (hJobs : run.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
    (i : TargetCCZIndex lam C) :
    let k := Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobs.symm) (targetCCZRootIndexEquiv lam C i)
    let root := run.rootAt k
    let input := B.selectedPhysicalInput run hJobs hDepth state
    input.root i = targetCCZRootPlacement root.layout hDepth (k.val*cczDistillationNodes depth) state ∧
      input.auxiliary i = root.layout.targetUseFreshPlacement := by
  exact ⟨rfl,rfl⟩

end QSampVerif
