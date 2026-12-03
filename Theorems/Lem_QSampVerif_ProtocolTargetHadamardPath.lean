import Theorems.Lem_QSampVerif_ProtocolTargetHadamardSuccessor
import Theorems.Lem_QSampVerif_ProtocolTargetHonestReadout

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 9800

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode TriorthogonalCCZ CCZInjection NativeEvalProgram

/-- The untouched coordinate chart includes the recipient H endpoint,
all other live logical packets, and the arbitrary surrounding reference. -/
def targetHadamardSpectators {Ref : Type*} {v depth ambient lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q)
    (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (memory : AmbientPacketReference ((targetHadamardLiveAddress i q hGate chart).trans global) → Ref)
    (r : AmbientPacketReference ((targetHadamardLiveAddress i q hGate chart).trans global)) :
    Report v × (Off q → Report v) × Ref :=
  let h := targetHadamardSpectatorWires i q hGate chart global
  (fun p => packetBit (r ⟨global (targetHadamardResourceAddress v depth lam C i q hGate (1,finProdFinEquiv p)),h.1 _⟩),
    fun a p => packetBit (r ⟨global (chart.place (a.1,finProdFinEquiv p)),h.2 a _⟩),memory r)

/-- The original and updated live register charts differ only at the
consumed logical operand, which moves to the original second H endpoint. -/
theorem targetHadamardBasis_beforeAfter {Ref : Type*} {v depth ambient lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q)
    (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (next : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C (i.val+1)) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (memory : AmbientPacketReference ((targetHadamardLiveAddress i q hGate chart).trans global) → Ref)
    (hNext : ∀ j, next.place (q,j) = targetHadamardResourceAddress v depth lam C i q hGate (1,j))
    (hKeep : ∀ a ≠ q, ∀ j, next.place (a,j) = chart.place (a,j)) (y : Qubits ambient) :
    let bell := ambientPacketBasis ((targetHadamardLiveAddress i q hGate chart).trans global) y
    let s := targetHadamardSpectators i q hGate chart global memory bell.2
    (ambientPacketBasis (chart.place.trans global) y).1 = (splitAt q (Report v)).symm (bell.1 0,s.2.1) ∧
    (ambientPacketBasis (next.place.trans global) y).1 = (splitAt q (Report v)).symm (s.1,s.2.1) := by
  intro bell s
  constructor
  · funext a
    by_cases h : a = q
    · subst a
      rw [splitAt_symm_same]
      rfl
    · rw [splitAt_symm_off (j := ⟨a,h⟩)]
      rfl
  · funext a p
    by_cases h : a = q
    · subst a
      rw [splitAt_symm_same,ambientPacketBasis_used]
      change packetBit (y (global (next.place (q,finProdFinEquiv p)))) = _
      rw [hNext]
      rfl
    · rw [splitAt_symm_off (j := ⟨a,h⟩),ambientPacketBasis_used]
      change packetBit (y (global (next.place (a,finProdFinEquiv p)))) = _
      rw [hKeep a h]
      rfl

/-- The literal shared interpreter H branch on the original core effects
one logical Hadamard. The frame and recipient packet agree with the
updated live table, and a failed strict report leaves zero amplitude. -/
theorem targetHadamardSharedBranch {Ref : Type*} {v depth ambient lam gates reports : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q)
    (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (next : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C (i.val+1)) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (memory : AmbientPacketReference ((targetHadamardLiveAddress i q hGate chart).trans global) → Ref)
    (hNext : ∀ j, next.place (q,j) = targetHadamardResourceAddress v depth lam C i q hGate (1,j))
    (hKeep : ∀ a ≠ q, ∀ j, next.place (a,j) = chart.place (a,j))
    (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v))
    (keys : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
    (ψ : Qubits (ambientWidth C.n (targetTicketBits lam C)) → Ref → ℂ) (reply : Qubits reports)
    (hCount : 2*(3*7^v) ≤ reports) (y : Qubits ambient) :
    let logical := ambientWidth C.n (targetTicketBits lam C)
    let place := (targetHadamardLiveAddress i q hGate chart).trans global
    let E := nativeBellReadEval (pairs := 1) place
    ∀ hGates : E.circ.flatten.length ≤ gates,
      let basis (x : Qubits ambient) := ambientPacketBasis place x
      let input (x : Qubits ambient) := encodeRegister v logical π keys ψ
        (ambientPacketBasis (chart.place.trans global) x).1 (memory (basis x).2) *
        encryptedHadamardResource v π first second ((basis x).1 1)
          ((targetHadamardSpectators i q hGate chart global memory (basis x).2).1)
      let record : SharedEvalRecord ambient gates reports := ⟨E,le_rfl,hGates,reply⟩
      let padded := List.ofFn reply
      let raw := nativeBellRawPair (pairs := 1) (fun j => padded.getD j.val false) 0
      sharedEvalCoreStep input record y = if evalReport E reports y = reply then
        match decodeBell v π (keys q) first raw with
        | none => 0
        | some b => authenticatedHadamardCoeff v π (keys q) first second raw b *
            encodeRegister v logical π (Function.update keys q (absorbLogicalFrame π second b.1 b.2))
              (logicalHadamardAt q ψ) (ambientPacketBasis (next.place.trans global) y).1 (memory (basis y).2)
      else 0 := by
  classical
  intro logical place E hGates basis input record padded raw
  rw [show sharedEvalCoreStep input record y = _ from sharedEvalCoreStep_fullWidth E hGates reply input y]
  split
  case isTrue he =>
    let spectator := targetHadamardSpectators i q hGate chart global memory
    have hState : input = ambientHonestHadamardState place q spectator π first second (encodeRegister v logical π keys ψ) := by
      funext x
      have hBefore := (targetHadamardBasis_beforeAfter i q hGate chart next global memory hNext hKeep x).1
      change encodeRegister v logical π keys ψ (ambientPacketBasis (chart.place.trans global) x).1 _ * _ = _
      rw [hBefore]
      rfl
    rw [hState]
    have hAfter := (targetHadamardBasis_beforeAfter i q hGate chart next global memory hNext hKeep y).2
    rw [hAfter]
    have hNative := targetNativeHadamardFactor place hCount q spectator π first second keys ψ y
    dsimp only at hNative
    rw [show evalReport (nativeBellReadEval (pairs := 1) place) reports y = reply from he] at hNative
    exact hNative
  case isFalse => rfl

end QSampVerif
