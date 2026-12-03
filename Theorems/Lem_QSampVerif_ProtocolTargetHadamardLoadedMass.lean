import Theorems.Lem_QSampVerif_ProtocolTargetHadamardAcceptedWeight

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode
open TriorthogonalCCZ CCZInjection NativeEvalProgram
open scoped BigOperators Classical

/-- On the original authenticated H resource and live register, the
actual public padded reports which pass strict Bell decoding carry all
of the incoming physical Born weight. -/
theorem targetHadamardLoadedPadded_mass {v depth ambient lam gates reports : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q)
    (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v))
    (keys : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
    (logical : QState (ambientWidth C.n (targetTicketBits lam C)))
    (ξ : (TargetHadamardOutside i q hGate chart global → Bool) → ℂ) (φ : QState ambient)
    (hCount : 2*(3*7^v) ≤ reports) :
    let resource := (targetHadamardResourceAddress v depth lam C i q hGate).trans global
    let place := (targetHadamardLiveAddress i q hGate chart).trans global
    let E := nativeBellReadEval (pairs := 1) place
    ∀ hGates : E.circ.flatten.length ≤ gates,
    (∀ x : Qubits ambient, φ x =
      encodeRegister v _ π keys (fun b (_ : Unit) => logical b) (ambientPacketBasis (chart.place.trans global) x).1 () *
        encryptedHadamardResource v π first second ((ambientPacketBasis resource x).1 0) ((ambientPacketBasis resource x).1 1) *
        ξ (fun w => x w.val)) →
    let record (reply : Qubits reports) : SharedEvalRecord ambient gates reports := ⟨E,le_rfl,hGates,reply⟩
    let valid (reply : Qubits reports) := ∃ raw : BellRecord v, targetHadamardPaddedReply hCount raw = reply ∧
      (decodeBell v π (keys q) first raw).isSome
    (∑ reply : Qubits reports, if valid reply then bornWeight (sharedEvalCoreStep φ (record reply)) else 0) = bornWeight φ := by
  intro resource place E hGates hInput record valid
  obtain ⟨next,hNext,hKeep,_⟩ := targetHadamardLiveSuccessor i q hGate chart global
  have hMemory (w : TargetHadamardOutside i q hGate chart global) : w.val ∉ Set.range place := by
    rintro ⟨⟨a,j⟩,he⟩
    fin_cases a
    · exact w.2.1 ⟨(q,j),he⟩
    · exact w.2.2 ⟨(0,j),he⟩
  let memory (r : AmbientPacketReference place) := fun w : TargetHadamardOutside i q hGate chart global => r ⟨w.val,hMemory w⟩
  let state := fun b r => ξ r * logical b
  let φ' (x : Qubits ambient) := encodeRegister v _ π keys state
        (ambientPacketBasis (chart.place.trans global) x).1 (memory (ambientPacketBasis place x).2) *
        encryptedHadamardResource v π first second ((ambientPacketBasis place x).1 1)
          ((targetHadamardSpectators i q hGate chart global memory (ambientPacketBasis place x).2).1)
  have hφ : φ = φ' := by
    funext x
    rw [hInput]
    have hFirst : (ambientPacketBasis resource x).1 0 = (ambientPacketBasis place x).1 1 := by
      funext j
      rw [ambientPacketBasis_used,ambientPacketBasis_used]
      rfl
    have hSecond : (ambientPacketBasis resource x).1 1 =
        (targetHadamardSpectators i q hGate chart global memory (ambientPacketBasis place x).2).1 := by
      funext j
      rw [ambientPacketBasis_used]
      rfl
    change _ = encodeRegister v _ π keys state (ambientPacketBasis (chart.place.trans global) x).1 (memory (ambientPacketBasis place x).2) * _
    rw [hFirst,hSecond,show state = (fun b r => ξ r * (fun b (_ : Unit) => logical b) b ()) from rfl,
      encodeRegister_mulRef _ _ _ _ (fun b (_ : Unit) => logical b) (fun _ => ()) ξ]
    dsimp only [memory,ambientPacketBasis_unused]
    ring
  rw [← targetHadamardAccepted_sum_padded hCount π (keys q) first (fun r => bornWeight (sharedEvalCoreStep φ (record r))),hφ]
  exact targetHadamardAccepted_weight i q hGate chart next global memory hNext hKeep π first second keys state hCount hGates

end QSampVerif
