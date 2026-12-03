import Theorems.Lem_QSampVerif_ProtocolTargetHistorySupport
import Theorems.Lem_QSampVerif_ProtocolTargetHadamardSpectators
import Theorems.Lem_QSampVerif_ProtocolTargetCompiledContinuation

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode TriorthogonalCCZ
open CCZInjection NativeEvalProgram
open scoped Classical

/-- One literal strict H branch leaves the next encoded logical prefix
and all later original resources with an independent retired history. -/
theorem targetHadamardHistory_step {v depth ambient lam gates reports : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q)
    (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (next : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C (i.val+1)) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (hNext : ∀ j, next.place (q,j) = targetHadamardResourceAddress v depth lam C i q hGate (1,j))
    (hKeep : ∀ a ≠ q, ∀ j, next.place (a,j) = chart.place (a,j))
    (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v))
    (keys : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
    (ξ : (TargetHadamardOutside i q hGate chart global → Bool) → ℂ)
    (future : QState ambient) (later : Set (Fin ambient))
    (raw : BellRecord v) (label : BellLabel) (hDecode : decodeBell v π (keys q) first raw = some label)
    (hCount : 2*(3*7^v) ≤ reports) (hSlots : 2*(3*7^v) ≤ gates) :
    let resource := (targetHadamardResourceAddress v depth lam C i q hGate).trans global
    let place := (targetHadamardLiveAddress i q hGate chart).trans global
    let command := nativeBellReadEval (pairs := 1) place
    let φ (x : Qubits ambient) := encodeRegister v _ π keys (fun b (_ : Unit) => targetLogicalStateAt lam C i.val b)
        (ambientPacketBasis (chart.place.trans global) x).1 () *
        encryptedHadamardResource v π first second ((ambientPacketBasis resource x).1 0) ((ambientPacketBasis resource x).1 1) *
        ξ (fun w => x w.val)
    (∀ p, place p ∉ later) →
    (∀ x y : Qubits ambient, (∀ j ∉ Set.range place, x j = y j) → future x = future y) →
    (∀ x y : Qubits ambient, (∀ j ∉ later, x j = y j) → φ x = φ y) →
    ∀ hGates : command.circ.flatten.length ≤ gates,
    let record : SharedEvalRecord ambient gates reports := ⟨command,le_rfl,hGates,targetHadamardPaddedReply hCount raw⟩
    let out := next.place.trans global
    let outKeys := Function.update keys q (absorbLogicalFrame π second label.1 label.2)
    ∃ history : AmbientPacketReference out → ℂ,
      (∀ r s : AmbientPacketReference out, (∀ j : {j : Fin ambient // j ∉ Set.range out},
        j.val ∉ later → r j = s j) → history r = history s) ∧
      sharedEvalCoreStep (fun x => future x * φ x) record = fun x => future x *
        ambientPacketState out (fun a r =>
          encodeRegister v _ π outKeys (fun b (_ : Unit) => targetLogicalStateAt lam C (i.val+1) b) a () * history r) x := by
  intro resource place command φ hDisjoint hFuture hPlain hGates record out outKeys
  let ops := nativeBellReadGateWord 1
  let reads := List.finRange 2
  have hOps : ops.length*(3*7^v) ≤ gates := by
    simpa only [ops,nativeBellReadGateWord_length,Nat.one_mul] using hSlots
  have hFactor : sharedEvalCoreStep (fun x => future x * φ x) record =
      fun x => future x * sharedEvalCoreStep φ record x :=
    sharedEvalCoreStep_packet_factor ops reads place _ hOps φ future hFuture
  have hSupport : ∀ x y : Qubits ambient, (∀ j ∉ later, x j = y j) →
      sharedEvalCoreStep φ record x = sharedEvalCoreStep φ record y :=
    sharedEvalCoreStep_packet_ignores ops reads place _ hOps φ later hDisjoint hPlain
  obtain ⟨ξ',hLogic⟩ := targetHadamardSharedProduct i q hGate chart next global hNext hKeep
    π first second keys (targetLogicalStateAt lam C i.val) ξ φ raw label hDecode hCount hGates (fun _ => rfl)
  have hLogical : logicalHadamardAt q (fun b (_ : Unit) => targetLogicalStateAt lam C i.val b) =
      fun b (_ : Unit) => targetLogicalStateAt lam C (i.val+1) b := by
    funext b r
    cases r
    rw [targetLogicalStateAt_succ lam C i b,hGate]
    rfl
  rw [hLogical] at hLogic
  refine targetHistory_step_withResources out π outKeys (targetLogicalStateAt lam C (i.val+1)) ?_
    (fun state => sharedEvalCoreStep state record) φ future later hFactor hSupport ⟨ξ',hLogic⟩
  rw [targetLogicalStateAt_weight]
  exact one_ne_zero

end QSampVerif
