import Theorems.Lem_QSampVerif_HonestAuthenticatedRegister
import Theorems.Lem_QSampVerif_TrapMeasurementTail

set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix

/-- Fixed raw X or Z measurement on just the addressed physical block. All
other blocks are kept in their original ciphertext coordinate order. -/
noncomputable def readAuthenticatedBlock {Ref : Type*} {v n : ℕ} (i : Fin n)
    (basis : MeasurementBasis) (raw : Report v) (state : RegisterBasis v n → Ref → ℂ)
    (other : Off i → Report v) (r : Ref) : ℂ :=
  let f := fun a t => state ((splitAt i (Report v)).symm (a,other)) t
  match basis with
  | .x => fourier f raw r
  | .z => f raw r

private theorem readFocus {Ref : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (i : Fin n) (ψ : Qubits n → Ref → ℂ) (other : Off i → Report v) :
    (fun a t => encodeRegister v n π k ψ ((splitAt i (Report v)).symm (a,other)) t) =
      fun a t => encrypt π (k i) (encodeWithTraps v (focusEncodedRegister v n π k i ψ)) a (other,t) := by
  funext a t
  rw [encodeRegister_focus v n π k i, splitAt_symm_same]
  have h : (fun j : Off i => (splitAt i (Report v)).symm (a,other) j.1) = other :=
    funext fun j => splitAt_symm_off i a other j
  rw [h]

/-- Strict direct raw computational readout, with the exact logical branch
and the pad removed from the actually measured block. -/
theorem readAuthenticatedBlock_z {Ref : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (i : Fin n) (ψ : Qubits n → Ref → ℂ)
    (raw : Report v) (other : Off i → Report v) (r : Ref) :
    readAuthenticatedBlock i .z raw (encodeRegister v n π k ψ) other r =
      match decodeRawZ (strictDecZ (Steane.checks v)) π (k i) raw with
      | none => 0
      | some b => zBranchScale v (k i) raw *
          focusEncodedRegister v n π k i ψ b (other,r) := by
  unfold readAuthenticatedBlock
  rw [readFocus π k i ψ other]
  exact decodeRawZ_branch v π (k i) (focusEncodedRegister v n π k i ψ) raw (other,r)

/-- Strict direct raw X readout on the actual addressed ciphertext.
Unconsumed wires and arbitrary prover memory can remain entangled. -/
theorem readAuthenticatedBlock_x {Ref : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (i : Fin n) (ψ : Qubits n → Ref → ℂ)
    (raw : Report v) (other : Off i → Report v) (r : Ref) :
    readAuthenticatedBlock i .x raw (encodeRegister v n π k ψ) other r =
      match decodeRawX (strictDecX (Steane.checks v)) π (k i) raw with
      | none => 0
      | some b => xBranchScale v (k i) raw *
          logicalHadamard (focusEncodedRegister v n π k i ψ) b (other,r) := by
  unfold readAuthenticatedBlock
  rw [readFocus π k i ψ other]
  dsimp only
  have h : fourier (fun a t => encrypt π (k i) (encodeWithTraps v (focusEncodedRegister v n π k i ψ))
      a (other,t)) raw r =
      fourier (encrypt π (k i) (encodeWithTraps v (focusEncodedRegister v n π k i ψ))) raw (other,r) := rfl
  rw [h]
  exact decodeRawX_branch v π (k i) (focusEncodedRegister v n π k i ψ) raw (other,r)

/-- The logical Pauli correction used in a verifier-only frame update. -/
noncomputable def logicalFrameAt {Ref : Type*} {n : ℕ} (i : Fin n) (x z : Bool)
    (ψ : Qubits n → Ref → ℂ) (q : Qubits n) (r : Ref) : ℂ :=
  (if z && xor (q i) x then -1 else 1) * ψ (Function.update q i (xor (q i) x)) r

private theorem focusEncodedRegister_frame {Ref : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (i : Fin n) (x z : Bool) (ψ : Qubits n → Ref → ℂ) :
    focusEncodedRegister v n π k i (logicalFrameAt i x z ψ) = logicalFrame x z (focusEncodedRegister v n π k i ψ) := by
  funext b ar
  unfold focusEncodedRegister logicalFrameAt logicalFrame
  simp only [splitAt_symm_same, splitAt_update, splitAt_symm_off, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- A Pauli correction changes only the exact selected key. Its scalar is the
physical authentication sign and can be tracked across coherent branches. -/
theorem encodeRegister_absorbFrame {Ref : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (i : Fin n) (x z : Bool) (ψ : Qubits n → Ref → ℂ)
    (a : RegisterBasis v n) (r : Ref) :
    encodeRegister v n π k (logicalFrameAt i x z ψ) a r =
      sign ((k i).z ⬝ᵥ logicalPhysicalMask π x) *
        encodeRegister v n π (Function.update k i (absorbLogicalFrame π (k i) x z)) ψ a r := by
  rw [encodeRegister_focus v n π k i, focusEncodedRegister_frame, encrypt_encodeWithTraps_frame,
    encodeRegister_focus _ _ _ (Function.update k i (absorbLogicalFrame π (k i) x z)) i,
    focusEncodedRegister_update, Function.update_self]

end QSampVerif.TrapCode
