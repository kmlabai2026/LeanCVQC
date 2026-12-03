import Theorems.Lem_QSampVerif_NativeBellPhysical
import Theorems.Lem_QSampVerif_AuthenticatedControlledResource

set_option autoImplicit false
set_option maxRecDepth 5300
set_option maxHeartbeats 2100000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode GardenHose CCZInjection

abbrev NativeControlledUnselected {n : ℕ} (site : Fin 2 ↪ Fin n) := {j : Fin n // j ∉ Set.range site}

abbrev NativeControlledReference (v : ℕ) {n : ℕ} (site : Fin 2 ↪ Fin n) (Ref : Type*) :=
  (Fin 4 → Report v) × ((NativeControlledUnselected site → Report v) × Ref)

private theorem joinCipherTracks_columns {A : Type*} (tr : Fin 4 ≃ Bool × Fin 2) (x : Fin 4 → A) :
    joinCipherTracks tr (fun i => x (tr.symm (false,i))) (fun i => x (tr.symm (true,i))) = x := by
  funext i
  rcases hi : tr i with ⟨b,j⟩
  have h : tr.symm (b,j) = i := (congrArg tr.symm hi.symm).trans (tr.symm_apply_apply i)
  cases b <;> simpa [joinCipherTracks,hi] using congrArg x h

/-- The selected member's actual resource and arbitrary coherent data in
its measured Bell chart, with every endpoint and spectator explicit. -/
noncomputable def ambientHonestControlledState {Ref : Type*} {v n ambient : ℕ}
    (place : Fin (8*2) × Fin (3*7^v) ↪ Fin ambient) (site : Fin 2 ↪ Fin n)
    (chart : AmbientPacketReference place → NativeControlledReference v site Ref)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (left right : Fin 8 → Pad (Positions v))
    (out : Fin 4 → Pad (Positions v)) (c : Bool) (φ : RegisterBasis v n → Ref → ℂ) : QState ambient :=
  ambientPacketState place fun a r =>
    let w := bellPacketBasis v 8 a
    let packet := packetData (fun i => (w i).1) (fun i => (w i).2)
    let z := chart r
    φ ((selectedRegister site (Report v)).symm (packet ∘ controlledInputSites split tracks,z.2.1)) z.2.2 *
      controlledResourceCipher split tracks π left right out c (fun i => packet i.1) z.1

/-- The new working basis selects the two actual upper output packets and
retains every other earlier working packet. -/
noncomputable def nativeControlledWorkingBasis {Ref : Type*} {v n : ℕ} (site : Fin 2 ↪ Fin n)
    (tracks : Fin 4 ≃ Bool × Fin 2) (z : NativeControlledReference v site Ref) : RegisterBasis v n :=
  (selectedRegister site (Report v)).symm (fun j => z.1 (tracks.symm (false,j)),z.2.1)

/-- The eight original placed Bell reads act by the native controlled-gadget
measurement, with the lower outputs retained as actual reference labels. -/
theorem nativeBellReadEval_honestControlledAt {Ref : Type*} {v n ambient : ℕ}
    (place : Fin (8*2) × Fin (3*7^v) ↪ Fin ambient) (site : Fin 2 ↪ Fin n)
    (chart : AmbientPacketReference place → NativeControlledReference v site Ref)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (left right : Fin 8 → Pad (Positions v))
    (out : Fin 4 → Pad (Positions v)) (c : Bool) (φ : RegisterBasis v n → Ref → ℂ) (x : Qubits ambient) :
    let b := ambientPacketBasis place x
    let z := chart b.2
    let raw := bellPacketBasis v 8 b.1
    runLayered (nativeBellReadEval (pairs := 8) place).circ
      (ambientHonestControlledState place site chart split tracks π left right out c φ) x =
      physicalControlledCNOTAt site split tracks π left right out c φ raw (fun j => z.1 (tracks.symm (true,j)))
        (nativeControlledWorkingBasis site tracks z) z.2.2 := by
  intro b z raw
  let F (w : Fin 8 → BellRecord v) (r : AmbientPacketReference place) :=
    let packet := packetData (fun i => (w i).1) (fun i => (w i).2)
    let t := chart r
    φ ((selectedRegister site (Report v)).symm (packet ∘ controlledInputSites split tracks,t.2.1)) t.2.2 *
      controlledResourceCipher split tracks π left right out c (fun i => packet i.1) t.1
  refine (nativeBellReadEval_measureRawPairs place F x).trans ?_
  unfold physicalControlledCNOTAt
  have hUp : nativeControlledWorkingBasis site tracks z ∘ site = fun j => z.1 (tracks.symm (false,j)) := by
    funext j
    exact selectedRegister_symm_used site _ _ j
  have hOff : (fun j : NativeControlledUnselected site => nativeControlledWorkingBasis site tracks z j.1) = z.2.1 :=
    funext fun j => selectedRegister_symm_unused site _ _ j
  rw [hUp,hOff,joinCipherTracks_columns]
  rfl

/-- The actual placed controlled Bell operation accepts and implements the
chosen logical CNOT with the exact original branch scalar, or has zero
amplitude when the strict original report is rejected. -/
theorem nativeBellReadEval_honestControlledFactor {Ref : Type*} {v n ambient : ℕ}
    (place : Fin (8*2) × Fin (3*7^v) ↪ Fin ambient) (site : Fin 2 ↪ Fin n)
    (chart : AmbientPacketReference place → NativeControlledReference v site Ref)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (left right : Fin 8 → Pad (Positions v))
    (out : Fin 4 → Pad (Positions v)) (c : Bool) (keys : RegisterKeys v n) (ψ : Qubits n → Ref → ℂ)
    (hKeys : packetData left right ∘ controlledInputSites split tracks = keys ∘ site) (x : Qubits ambient) :
    let b := ambientPacketBasis place x
    let z := chart b.2
    let raw := bellPacketBasis v 8 b.1
    let a := nativeControlledWorkingBasis site tracks z
    let down := fun j => z.1 (tracks.symm (true,j))
    runLayered (nativeBellReadEval (pairs := 8) place).circ
      (ambientHonestControlledState place site chart split tracks π left right out c (encodeRegister v n π keys ψ)) x =
      match decodeBellPairs v 8 π left right raw with
      | none => 0
      | some label => controlledCNOTRawScalar split tracks π left right out c raw label down *
          encodeRegister v n π (controlledRegisterKeys site split tracks π keys out c label)
            (if c then logicalCNOTAt site ψ else ψ) a z.2.2 := by
  intro b z raw a down
  refine (nativeBellReadEval_honestControlledAt place site chart split tracks π left right out c (encodeRegister v n π keys ψ) x).trans ?_
  cases h : decodeBellPairs v 8 π left right raw with
  | none => exact physicalControlledCNOTAt_reject site split tracks π keys left right out c hKeys ψ raw h a down z.2.2
  | some label => exact physicalControlledCNOTAt_factor site split tracks π keys left right out c hKeys ψ raw label h a down z.2.2

end QSampVerif.TriorthogonalCCZ
