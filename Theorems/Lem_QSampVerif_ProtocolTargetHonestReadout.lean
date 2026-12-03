import Theorems.Lem_QSampVerif_NativePlacedHonestHadamard
import Theorems.Lem_QSampVerif_AuthenticatedLastRead
import Theorems.Lem_QSampVerif_NativeSharedProtocolCore

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection TriorthogonalCCZ NativeEvalProgram Steane

/-- A full-width native command acts directly on the original core, with
exactly the shared interpreter's padded chronological projector. -/
theorem sharedEvalCoreStep_fullWidth {gates reports : ℕ} (E : EvalCircuit)
    (hGates : E.circ.flatten.length ≤ gates) (reply : Qubits reports) (ψ : QState E.N) (x : Qubits E.N) :
    sharedEvalCoreStep ψ (⟨E,le_rfl,hGates,reply⟩ : SharedEvalRecord E.N gates reports) x =
      if evalReport E reports x = reply then runLayered E.circ ψ x else 0 := by
  classical
  let e : Fin E.N ↪ Fin E.N := Fin.castLEEmb le_rfl
  have hWire (j : Fin E.N) : e j = j := Fin.ext rfl
  have hBasis : x ∘ e = x := funext fun j => congrArg x (hWire j)
  have hState : (fun a => ψ (replaceBits e x a)) = ψ := by
    funext a
    apply congrArg ψ
    funext j
    have h := replaceBits_inside e x a j
    rwa [hWire] at h
  change (if desiredReport E.outW (x ∘ e) = reply then runLayered (embedCircuit e E.circ) ψ x else 0) = _
  rw [runEmbedded_apply,hBasis,hState]
  rfl

/-- Terminal commands have no intervening circuit operations. Their
shared interpreter step projects the original core in the reported basis. -/
theorem sharedEvalCoreStep_nativeTerminal {v ambient gates reports : ℕ}
    (place : Fin 1 × Fin (3*7^v) ↪ Fin ambient) (reply : Qubits reports) (ψ : QState ambient) (x : Qubits ambient) :
    let E := nativePacketReadEval .z place
    let record : SharedEvalRecord ambient gates reports := ⟨E,le_rfl,Nat.zero_le _,reply⟩
    sharedEvalCoreStep ψ record x = if evalReport E reports x = reply then ψ x else 0 :=
  sharedEvalCoreStep_fullWidth (nativePacketReadEval .z place) (Nat.zero_le gates) reply ψ x

/-- The beginning of a literal padded reply is the same ordered report
as the native command with its exact report width. -/
theorem evalReport_getD_padded {reports count : ℕ} (E : EvalCircuit) (hCount : count ≤ reports) (x : Qubits E.N) :
    (fun j : Fin count => (List.ofFn (evalReport E reports x)).getD j.val false) = evalReport E count x := by
  funext j
  have h : j.val < (List.ofFn (evalReport E reports x)).length := by
    rw [List.length_ofFn]
    exact j.isLt.trans_le hCount
  rw [List.getD_eq_getElem _ _ h,List.getElem_ofFn]
  rfl

/-- The H verifier consumes the actual two Bell packets at the beginning
of the honest shared interpreter's padded reply. -/
theorem targetNativeHadamardReport {v ambient reports : ℕ}
    (place : Fin 2 × Fin (3*7^v) ↪ Fin ambient) (hCount : 2*(3*7^v) ≤ reports) (x : Qubits ambient) :
    let b := (ambientPacketBasis place x).1
    let E := nativeBellReadEval (pairs := 1) place
    let raw := List.ofFn (evalReport E reports x)
    nativeBellRawPair (pairs := 1) (fun j => raw.getD j.val false) 0 = (b 0,b 1) := by
  intro b E raw
  dsimp only [raw]
  rw [evalReport_getD_padded E hCount x]
  exact congrFun (nativeBellReadEval_rawPairs (pairs := 1) place x) 0

/-- A terminal Z command consumes the actual ordered physical packet at
the beginning of the same public padded reply format. -/
theorem targetNativeTerminalReport {v ambient reports : ℕ}
    (place : Fin 1 × Fin (3*7^v) ↪ Fin ambient) (hCount : 3*7^v ≤ reports) (x : Qubits ambient) :
    let E := nativePacketReadEval .z place
    let raw := List.ofFn (evalReport E reports x)
    nativeRawPacket (reports := 1) (fun j => raw.getD j.val false) 0 = (ambientPacketBasis place x).1 0 := by
  intro E raw
  dsimp only [raw]
  rw [evalReport_getD_padded E (show 1*(3*7^v) ≤ reports by simpa only [Nat.one_mul] using hCount) x]
  exact packetCliffordEval_rawPacket_of_length place [] [0] rfl x 0

/-- The literal padded H decoder rejects only zero-amplitude honest branches.
Every supported branch is the encoded logical H with its decoded frame. -/
theorem targetNativeHadamardFactor {Ref : Type*} {v n ambient reports : ℕ}
    (place : Fin 2 × Fin (3*7^v) ↪ Fin ambient) (hCount : 2*(3*7^v) ≤ reports) (i : Fin n)
    (spectator : AmbientPacketReference place → Report v × (Off i → Report v) × Ref)
    (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v)) (keys : RegisterKeys v n)
    (ψ : Qubits n → Ref → ℂ) (x : Qubits ambient) :
    let E := nativeBellReadEval (pairs := 1) place
    let basis := ambientPacketBasis place x
    let retained := spectator basis.2
    let padded := List.ofFn (evalReport E reports x)
    let raw := nativeBellRawPair (pairs := 1) (fun j => padded.getD j.val false) 0
    runLayered E.circ (ambientHonestHadamardState place i spectator π first second (encodeRegister v n π keys ψ)) x =
      match decodeBell v π (keys i) first raw with
      | none => 0
      | some b => authenticatedHadamardCoeff v π (keys i) first second raw b *
          encodeRegister v n π (Function.update keys i (absorbLogicalFrame π second b.1 b.2))
            (logicalHadamardAt i ψ) ((splitAt i (Report v)).symm (retained.1,retained.2.1)) retained.2.2 := by
  intro E basis retained padded raw
  have h := targetNativeHadamardReport place hCount x
  change raw = (basis.1 0,basis.1 1) at h
  rw [h]
  exact nativeBellReadEval_honestHadamardFactor place i spectator π first second keys ψ x

/-- The literal padded terminal Z decoder rejects only zero-amplitude honest
branches, leaving the remaining encoded state and all references intact. -/
theorem targetNativeTerminalFactor {Ref : Type*} {v n ambient reports : ℕ}
    (place : Fin 1 × Fin (3*7^v) ↪ Fin ambient) (hCount : 3*7^v ≤ reports)
    (spectator : AmbientPacketReference place → RegisterBasis v n × Ref)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v (n+1))
    (ψ : Qubits (n+1) → Ref → ℂ) (x : Qubits ambient) :
    let E := nativePacketReadEval .z place
    let basis := ambientPacketBasis place x
    let retained := spectator basis.2
    let padded := List.ofFn (evalReport E reports x)
    let raw := nativeRawPacket (reports := 1) (fun j => padded.getD j.val false) 0
    let input := ambientPacketState place fun b r => encodeRegister v (n+1) π keys ψ
      (Fin.snoc (spectator r).1 (b 0)) (spectator r).2
    runLayered E.circ input x =
      match decodeRawZ (strictDecZ (Steane.checks v)) π (keys (Fin.last n)) raw with
      | none => 0
      | some b => zBranchScale v (keys (Fin.last n)) raw *
          encodeRegister v n π (fun j => keys j.castSucc) (logicalReadLast .z b ψ) retained.1 retained.2 := by
  intro E basis retained padded raw input
  have h := targetNativeTerminalReport place hCount x
  change raw = basis.1 0 at h
  rw [h]
  have hRead := nativePacketReadEval_amplitude .z place
    (fun b r => encodeRegister v (n+1) π keys ψ (Fin.snoc (spectator r).1 b) (spectator r).2) x
  change runLayered E.circ input x = encodeRegister v (n+1) π keys ψ (Fin.snoc retained.1 (basis.1 0)) retained.2 at hRead
  exact hRead.trans ((physicalReadLast_eq_basisAmplitude .z (basis.1 0) (encodeRegister v (n+1) π keys ψ)
    retained.1 retained.2).symm.trans (physicalReadLast_z π keys ψ (basis.1 0) retained.1 retained.2))

end QSampVerif
