import Theorems.Lem_QSampVerif_ProtocolTargetPhysicalPadInput
import Theorems.Lem_QSampVerif_ProtocolTargetSelectedLayout
import Theorems.Lem_QSampVerif_ProtocolTargetResourceKeyUnique

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 12500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

private theorem targetAcceptedHadamardPadRows {v depth ambient lam : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C) (i : TargetHadamardIndex lam C) :
    let plans := preparationRosterPlans v depth B.bits B.perm (protocolPreparationJobs lam C) B.tapes
    ∃ keys : RegisterKeys v 2, ∀ (L : PreparationLeafPlacement .hadamard v B.base ambient B.sourceRounds plans),
      B.roster[targetInstructionRosterBase lam C i.val.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) →
      ∀ r : Fin 2, keys r = distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
        (L.distillationBank B.keys) 0 depth ⟨r.val,r.isLt⟩ := by
  intro plans
  have hGate : ∃ q : Fin (Width lam C), (compiledTargetWord lam C)[i.val] = .h q := by
    cases h : (compiledTargetWord lam C)[i.val] with
    | h q => exact ⟨q,rfl⟩
    | ccz a b c =>
      have ht := i.2
      rw [h] at ht
      contradiction
  obtain ⟨q,h⟩ := hGate
  obtain ⟨L,_,_,_,hRoster,_⟩ := targetHadamardFromAcceptedRoster v depth B.bits B.base ambient B.sourceRounds lam C B.perm
    B.tapes B.keys B.tapesLength B.dataFits B.keysFit i.val q h
  let pad (r : Fin 2) := distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
    (L.distillationBank B.keys) 0 depth ⟨r.val,r.isLt⟩
  refine ⟨pad,?_⟩
  intro other hOther r
  have hBank : L.distillationBank B.keys = other.distillationBank B.keys := targetDistillationKeyRecords_injective
    (Option.some.inj (hRoster.symm.trans hOther))
  unfold pad
  rw [hBank]

/-- The exact original key tape comes from the initialized zero bank,
the original authenticated H records and the original Section 10 root
and untouched auxiliary records of each CCZ gate. -/
noncomputable def TargetAcceptedLayout.selectedPadInput {v depth ambient lam : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C) (run : NativeCCZRun v depth ambient)
    (hJobs : run.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
    (initial : RegisterKeys v (Width lam C)) : TargetPhysicalPadInput v lam C where
  initial := (padComponents (Positions v)).symm ∘ initial
  hadamard i :=
    let keys := (targetAcceptedHadamardPadRows B i).choose
    ((padComponents (Positions v)).symm (keys 0),(padComponents (Positions v)).symm (keys 1))
  ccz i :=
    let k := Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobs.symm) (targetCCZRootIndexEquiv lam C i)
    let root := run.rootAt k
    let P := root.layout
    let rootPad := state.live (targetCCZRootPlacement P hDepth (k.val*cczDistillationNodes depth) state)
      (targetCCZRootOrigin P hDepth (k.val*cczDistillationNodes depth) state root.keyDigits)
    let A := (P.targetAuxiliaryBank_exists root.keyDigits).choose
    ((padComponents (Positions v)).symm ∘ rootPad, fun p =>
      let o := A.keyOrigin p
      (padComponents (Positions v)).symm (nativePreparedPacketKeys o.kind v o.bank o.first o.height o.row))

theorem TargetAcceptedLayout.selectedPadInput_hadamard {v depth ambient lam : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C) (run : NativeCCZRun v depth ambient)
    (hJobs : run.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
    (initial : RegisterKeys v (Width lam C)) (i : TargetHadamardIndex lam C) :
    let plans := preparationRosterPlans v depth B.bits B.perm (protocolPreparationJobs lam C) B.tapes
    let fresh := (B.selectedPadInput run hJobs hDepth state initial).hadamard i
    ∀ (L : PreparationLeafPlacement .hadamard v B.base ambient B.sourceRounds plans),
      B.roster[targetInstructionRosterBase lam C i.val.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) →
      padComponents _ fresh.1 = distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
        (L.distillationBank B.keys) 0 depth ⟨0,by decide⟩ ∧
      padComponents _ fresh.2 = distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
        (L.distillationBank B.keys) 0 depth ⟨1,by decide⟩ := by
  intro plans fresh L hL
  have h := (targetAcceptedHadamardPadRows B i).choose_spec L hL
  exact ⟨((padComponents (Positions v)).apply_symm_apply _).trans (h 0),
    ((padComponents (Positions v)).apply_symm_apply _).trans (h 1)⟩

theorem TargetAcceptedLayout.selectedPadInput_ccz {v depth ambient lam : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C) (run : NativeCCZRun v depth ambient)
    (hJobs : run.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
    (initial : RegisterKeys v (Width lam C)) (i : TargetCCZIndex lam C) :
    let k := Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobs.symm) (targetCCZRootIndexEquiv lam C i)
    let root := run.rootAt k
    let P := root.layout
    let node := k.val*cczDistillationNodes depth
    let fresh := (B.selectedPadInput run hJobs hDepth state initial).ccz i
    (∀ q, state.live (targetCCZRootPlacement P hDepth node state) (targetCCZRootOrigin P hDepth node state root.keyDigits) q =
      padComponents _ (fresh.1 q)) ∧
    ∀ (A : TargetCCZAuxiliaryBank v root.before.length depth P.roster) (q : TargetCCZAuxPacket),
      let o := A.keyOrigin q
      nativePreparedPacketKeys o.kind v o.bank o.first o.height o.row = padComponents _ (fresh.2 q) := by
  intro k root P node fresh
  constructor
  · intro q
    exact ((padComponents (Positions v)).apply_symm_apply _).symm
  · intro A q o
    let original := (P.targetAuxiliaryBank_exists root.keyDigits).choose
    have h : (A.keyOrigin q).bank = (original.keyOrigin q).bank := A.keyOrigin_bank_eq original q
    change nativePreparedPacketKeys q.kind v (A.keyOrigin q).bank 0 depth q.row =
      padComponents _ ((padComponents (Positions v)).symm (nativePreparedPacketKeys q.kind v (original.keyOrigin q).bank 0 depth q.row))
    rw [h,Equiv.apply_symm_apply]

end QSampVerif
