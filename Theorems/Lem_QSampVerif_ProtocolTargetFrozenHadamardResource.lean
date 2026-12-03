import Theorems.Lem_QSampVerif_ProtocolTargetResourceKeyUnique
import Theorems.Lem_QSampVerif_ProtocolTargetAcceptedLayout
import Theorems.Lem_QSampVerif_ProtocolTargetHadamardFromRoster

set_option autoImplicit false
set_option maxHeartbeats 960000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode TriorthogonalCCZ
open CCZInjection Distillation

/-- A future H column uses the two original selected endpoints and their
actual replayed pads. Its keys are fixed by that original roster record
on every later view, independently of the live Hadamard operand. -/
theorem targetFrozenHadamardResource_spec {v depth ambient lam : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C) (π : Equiv.Perm (Positions v))
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q) :
    let plans := preparationRosterPlans v depth B.bits B.perm (protocolPreparationJobs lam C) B.tapes
    let place := (targetHadamardResourceAddress v depth lam C i q hGate).trans B.place
    ∃ (pads : RegisterKeys v 2) (resource : QState ambient),
      (∀ x, resource x = encryptedHadamardResource v π (pads 0) (pads 1)
        ((ambientPacketBasis place x).1 0) ((ambientPacketBasis place x).1 1)) ∧
      (∀ (L : PreparationLeafPlacement .hadamard v B.base ambient B.sourceRounds plans),
        B.roster[targetInstructionRosterBase lam C i.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) →
        ∀ r : Fin 2, pads r = distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
          (L.distillationBank B.keys) 0 depth r) ∧
      ∀ x y : Qubits ambient,
        (∀ (a : PreparedRosterAddress v depth (protocolPreparationJobs lam C)),
          a.1.val = targetInstructionRosterBase lam C i.val → x (B.place a) = y (B.place a)) →
        resource x = resource y := by
  intro plans place
  obtain ⟨L,_,_,_,hRecord,_⟩ := targetHadamardFromAcceptedRoster v depth B.bits B.base ambient B.sourceRounds
    lam C B.perm B.tapes B.keys B.tapesLength B.dataFits B.keysFit i q hGate
  let pads (r : Fin 2) := distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
    (L.distillationBank B.keys) 0 depth r
  let resource (x : Qubits ambient) := encryptedHadamardResource v π (pads 0) (pads 1)
    ((ambientPacketBasis place x).1 0) ((ambientPacketBasis place x).1 1)
  refine ⟨pads,resource,fun _ => rfl,?_,?_⟩
  · intro other hOther r
    have he := targetDistillationKeyRecords_injective (Option.some.inj (hRecord.symm.trans hOther))
    unfold pads
    rw [he]
  · intro x y hAgree
    have hBasis : (ambientPacketBasis place x).1 = (ambientPacketBasis place y).1 := by
      funext r j
      rw [ambientPacketBasis_used,ambientPacketBasis_used]
      apply congrArg packetBit
      apply hAgree
      exact targetHadamardResourceAddress_job v depth lam C i q hGate r (finProdFinEquiv j)
    simp only [resource,hBasis]

end QSampVerif
