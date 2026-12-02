import Theorems.Lem_QSampVerif_CCZPhysicalBellTwirl
import Theorems.Lem_QSampVerif_CCZSequentialBellReads
import Theorems.Lem_QSampVerif_HonestAuthenticatedRegister

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode PauliBinary
open scoped Matrix Classical

/-- The physical Hadamard pair with its live output endpoint encrypted. Its
consumed first endpoint has yet to receive its independent input pad. -/
noncomputable def hadamardOutputResource (v : ℕ) (π : Equiv.Perm (Positions v))
    (second : Pad (Positions v)) (a b : Report v) : ℂ :=
  encrypt π second (attachTrapsPair (steanePairAmplitude v
    (fun ij (_ : Unit) => Distillation.hadamardPair ij.1 ij.2)) a) b ()

theorem encryptedHadamardResource_outputOnly (v : ℕ) (π : Equiv.Perm (Positions v))
    (first second : Pad (Positions v)) (a b : Report v) :
    encryptedHadamardResource v π first second a b = PauliBinary.sign (first.z ⬝ᵥ (a + first.x)) *
      hadamardOutputResource v π second (rawZIndex π first a) b := by
  simp only [encryptedHadamardResource, encryptPair, hadamardOutputResource, encrypt,
    PauliBinary.sign_add, mul_assoc]

private abbrev LiveBasis (v n : ℕ) (Ref : Type*) := RegisterBasis v n × Ref

/-- Literal resource loading before the Bell cut on the addressed wire. The
other authenticated packets and prover reference remain in their original basis. -/
noncomputable def nativeHadamardPreparation (v n : ℕ) (π : Equiv.Perm (Positions v))
    (i : Fin n) (second : Pad (Positions v)) (Ref : Type*) :
    Matrix ((Fin 1 → BellRecord v) × LiveBasis v n Ref) (LiveBasis v n Ref) ℂ :=
  Matrix.of fun w y =>
    if y = (Function.update w.2.1 i (w.1 0).1,w.2.2) then
      hadamardOutputResource v π second (w.1 0).2 (w.2.1 i)
    else 0

theorem nativeHadamardPreparation_apply {Ref : Type*} [Fintype Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n) (second : Pad (Positions v))
    (ψ : RegisterBasis v n → Ref → ℂ) (w : Fin 1 → BellRecord v) (a : LiveBasis v n Ref) :
    (nativeHadamardPreparation v n π i second Ref *ᵥ (fun x => ψ x.1 x.2)) (w,a) =
      hadamardOutputResource v π second (w 0).2 (a.1 i) *
        ψ (Function.update a.1 i (w 0).1) a.2 := by
  simp only [Matrix.mulVec, dotProduct, nativeHadamardPreparation, Matrix.of_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Only the data ciphertext sent to the Bell gadget receives this independent
pad. Its auxiliary output pad remains the fixed parameter of the cut. -/
noncomputable def padHadamardInput {Ref : Type*} {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (i : Fin n) (p : Pad (Positions v))
    (ψ : RegisterBasis v n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) : ℂ :=
  encrypt π p (fun z t => ψ (Function.update a i z) t) (a i) r

theorem nativeHadamardPreparation_withPads {Ref : Type*} [Fintype Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n)
    (p first second : Pad (Positions v)) (ψ : RegisterBasis v n → Ref → ℂ)
    (w : Fin 1 → BellRecord v) (a : LiveBasis v n Ref) :
    encryptBellPackets v 1 π (fun _ => p) (fun _ => first) (fun x s =>
      (nativeHadamardPreparation v n π i second Ref *ᵥ (fun t => ψ t.1 t.2)) (x,s)) w a =
      padHadamardInput π i p ψ (Function.update a.1 i (w 0).1) a.2 *
        encryptedHadamardResource v π first second (w 0).2 (a.1 i) := by
  simp only [encryptBellPackets, Fin.prod_univ_one, nativeHadamardPreparation_apply,
    encryptedHadamardResource_outputOnly, padHadamardInput, encrypt, Function.update_self,
    Function.update_idem, PauliBinary.sign_add]
  ring

/-- The zero-history branch of the compiled cut agrees exactly with the
literal physical Hadamard invocation, even on malformed data ciphertext. -/
theorem nativeHadamardPreparation_clean {Ref : Type*} [Fintype Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n)
    (p first second : Pad (Positions v)) (ψ : RegisterBasis v n → Ref → ℂ)
    (raw : BellRecord v) (a : RegisterBasis v n) (r : Ref) :
    attackedPhysicalBellPackets v 1 (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
      (encryptBellPackets v 1 π (fun _ => p) (fun _ => first) (fun x s =>
        (nativeHadamardPreparation v n π i second Ref *ᵥ (fun y => ψ y.1 y.2)) (x,s)))
        (fun _ => raw) (a,r) =
      physicalHadamardAt v n π i first second raw (padHadamardInput π i p ψ) a r := by
  rw [attackedPhysicalBellPackets, bellReadMatrix_clean, ← sequentialBellReads_eq_measureRawPairs]
  simp only [sequentialBellReads, nativeHadamardPreparation_withPads, Fin.cons_zero]
  rfl

private abbrev NativeHadamardPadTable (v : ℕ) :=
  (Fin 1 → Pad (Positions v)) × (Fin 1 → Pad (Positions v))

private abbrev NativeHadamardWord (v : ℕ) := Fin (1 * (3 * 7 ^ v + 3 * 7 ^ v)) → ZMod 2

private noncomputable instance (v : ℕ) : Fintype (NativeHadamardPadTable v) :=
  Fintype.ofEquiv _ (physicalBellPadEquiv v 1).symm

/-- The literal H Bell measurement with a fixed physical post-CNOT Pauli.
The measured data packet and the first resource endpoint keep their raw labels. -/
noncomputable def attackedNativeHadamardAt {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (i : Fin n) (first second : Pad (Positions v)) (faults : NativeHadamardPadTable v)
    (raw : BellRecord v) (input : RegisterBasis v n → Ref → ℂ) : LiveBasis v n Ref → ℂ :=
  attackedPhysicalBellPackets v 1 faults.1 faults.2
    (fun w (s : LiveBasis v n Ref) => input (Function.update s.1 i (w 0).1) s.2 *
      encryptedHadamardResource v π first second (w 0).2 (s.1 i)) (fun _ => raw)

private theorem decodeBellPairs_one (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Fin 1 → Pad (Positions v)) (raw : BellRecord v) (d : BellLabel) :
    decodeBellPairs v 1 π p q (fun _ => raw) = some (fun _ => d) ↔ decodeBell v π (p 0) (q 0) raw = some d := by
  rw [decodeBellPairs_eq_some]
  exact ⟨fun h => h 0, fun h i => by rw [Subsingleton.elim i 0]; exact h⟩

/-- The actual one-pair Hadamard invocation admits the compiled arbitrary-M
Fourier expansion with its original strict Bell check and live endpoint pad. -/
theorem nativeHadamardUseRound_twirl_attackedDyads {Ref B : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n) (second : Pad (Positions v))
    (M : Matrix (NativeHadamardWord v × B) (NativeHadamardWord v × LiveBasis v n Ref) ℂ)
    (raw : BellRecord v) (decoded : BellLabel) (ψ χ : RegisterBasis v n → Ref → ℂ) :
    let a := physicalBellUseRound v 1 π (nativeHadamardPreparation v n π i second Ref)
      M (fun _ => raw) (fun _ => decoded)
    (∑ p : NativeHadamardPadTable v,
      if decodeBell v π (p.1 0) (p.2 0) raw = some decoded then
        ∑ faults : NativeHadamardPadTable v,
          let R := Distillation.retainedPauliResidual a.attack (bellFaultWord v 1 faults.1 faults.2) a.raw
          let F (φ : RegisterBasis v n → Ref → ℂ) := R *ᵥ attackedNativeHadamardAt v n π i
            (p.2 0) second faults raw (padHadamardInput π i (p.1 0) φ)
          Matrix.vecMulVec (F ψ) (star (F χ))
      else 0) = (Fintype.card (NativeHadamardWord v) : ℂ) •
        Distillation.acceptingTwirlRound a.prepare a.attack a.accept a.raw
          (Matrix.vecMulVec (fun x => ψ x.1 x.2) (star (fun x => χ x.1 x.2))) := by
  dsimp only
  have h := physicalBellUseRound_twirl_attackedPackets v 1 π
    (nativeHadamardPreparation v n π i second Ref) M (fun _ => raw) (fun _ => decoded)
      (fun x => ψ x.1 x.2) (fun x => χ x.1 x.2)
  dsimp only at h
  have hPrepare (p : NativeHadamardPadTable v) (φ : RegisterBasis v n → Ref → ℂ) :
      encryptBellPackets v 1 π p.1 p.2 (fun x s =>
        (nativeHadamardPreparation v n π i second Ref *ᵥ (fun y => φ y.1 y.2)) (x,s)) =
      fun w (s : LiveBasis v n Ref) => padHadamardInput π i (p.1 0) φ
        (Function.update s.1 i (w 0).1) s.2 * encryptedHadamardResource v π (p.2 0) second (w 0).2 (s.1 i) := by
    have hFirst : (fun _ : Fin 1 => p.1 0) = p.1 := funext fun j => congrArg p.1 (Subsingleton.elim 0 j)
    have hSecond : (fun _ : Fin 1 => p.2 0) = p.2 := funext fun j => congrArg p.2 (Subsingleton.elim 0 j)
    funext w s
    have h := nativeHadamardPreparation_withPads v n π i (p.1 0) (p.2 0) second φ w s
    rw [hFirst, hSecond] at h
    exact h
  have hCheck (p : NativeHadamardPadTable v) := decodeBellPairs_one v π p.1 p.2 raw decoded
  simpa only [hPrepare, hCheck, attackedNativeHadamardAt] using h

end QSampVerif.CCZInjection
