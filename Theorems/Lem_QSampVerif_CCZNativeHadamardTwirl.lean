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

private theorem encodeBellPairs_one {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (ψ : BellLabel → Ref → ℂ) (w : Fin 1 → BellRecord v) (r : Ref) :
    encodeBellPairs v 1 π (fun _ => p) (fun _ => q) (fun z => ψ (z 0)) w r =
      encodedPair v π p q ψ (w 0).1 (w 0).2 r := by
  unfold encodeBellPairs
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) BellLabel).symm]
  simpa only [Equiv.funUnique, Equiv.piUnique_symm_apply, Fin.prod_univ_one, uniqueElim_const] using
    (encodedPair_as_kernel v π p q ψ (w 0).1 (w 0).2 r).symm

/-- On the authenticated input block, each actual H Pauli term matches the
encoded one-pair formula, with every other ciphertext block in the reference. -/
theorem attackedNativeHadamardAt_eq_attackedBellPairs {Ref : Type*} {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (i : Fin n) (key : RegisterKeys v n)
    (first second e f : Pad (Positions v)) (raw : BellRecord v) (ψ : QAlgorithms.Qubits n → Ref → ℂ)
    (a : RegisterBasis v n) (r : Ref) :
    attackedNativeHadamardAt v n π i first second (fun _ => e, fun _ => f) raw
        (encodeRegister v n π key ψ) (a,r) =
      attackedBellPairs v 1 π (fun _ => key i) (fun _ => first) (fun _ => e) (fun _ => f)
        (fun x => hadamardMagicInput v π second (focusEncodedRegister v n π key i ψ) (x 0))
        (fun _ => raw) (a i,((fun j : Off i => a j.1),r)) := by
  let ar := ((fun j : Off i => a j.1),r)
  let φ := focusEncodedRegister v n π key i ψ
  have hInput (x : Report v) : encodeRegister v n π key ψ (Function.update a i x) r =
      encrypt π (key i) (encodeWithTraps v φ) x ar := by
    rw [encodeRegister_focus v n π key i, Function.update_self]
    have hOff : (fun j : Off i => (Function.update a i x) j.1) = (fun j : Off i => a j.1) := by
      funext j
      exact Function.update_of_ne j.2 x a
    rw [hOff]
  rw [← attackedPhysicalBellPackets_encoded]
  unfold attackedNativeHadamardAt attackedPhysicalBellPackets
  congr 1
  funext w
  simp only [hInput, encodeBellPairs_one]
  exact (authenticatedHadamardInput_factors v π (key i) first second φ (w 0).1 (w 0).2 (a i) ar).symm

/-- The actual trailing resource endpoint remains encrypted under its supplied
key while only the two original measured H pads are averaged. -/
noncomputable def nativeHadamardRawDensity {Ref : Type*} {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (i : Fin n) (key : RegisterKeys v n)
    (second e f : Pad (Positions v)) (raw : BellRecord v) (b : BellLabel)
    (ψ : QAlgorithms.Qubits n → Ref → ℂ) (a a' : RegisterBasis v n) (r s : Ref) : ℂ :=
  (Fintype.card (BellPads v 1) : ℂ)⁻¹ * ∑ P : BellPads v 1,
    let K := bellPads v 1 P
    let p := (K 0).1
    let first := (K 0).2
    let F := attackedNativeHadamardAt v n π i first second (fun _ => e, fun _ => f)
      raw (encodeRegister v n π (Function.update key i p) ψ)
    if decodeBell v π p first raw = some b then F (a,r) * star (F (a',s)) else 0

/-- Each low-weight physical H history either rejects or leaves exactly the
updated authenticated Hadamard output at the original raw report. -/
theorem nativeHadamardRawDensity_lowWeight {Ref : Type*} {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (i : Fin n) (key : RegisterKeys v n)
    (second e f : Pad (Positions v)) (raw : BellRecord v) (b : BellLabel)
    (ψ : QAlgorithms.Qubits n → Ref → ℂ) (a a' : RegisterBasis v n) (r s : Ref)
    (he : (MeasurementBasis.x.flipSupport e).card < 3 ^ v)
    (hf : (MeasurementBasis.z.flipSupport f).card < 3 ^ v) :
    nativeHadamardRawDensity π i key second e f raw b ψ a a' r s =
      if MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f then
        let k' := Function.update key i (absorbLogicalFrame π second b.1 b.2)
        let φ := logicalHadamardAt i ψ
        (Fintype.card (BellRecord v) : ℂ)⁻¹ * ((4 : ℂ)⁻¹ *
          (encodeRegister v n π k' φ a r * star (encodeRegister v n π k' φ a' s)))
      else 0 := by
  let φ := focusEncodedRegister v n π key i ψ
  let R (a : RegisterBasis v n) (t : Ref) := (a i,((fun j : Off i => a j.1),t))
  let Q := encryptedHadamardRawDensity v π second φ e f raw b (R a r) (R a' s)
  have hDensity : nativeHadamardRawDensity π i key second e f raw b ψ a a' r s = Q := by
    unfold nativeHadamardRawDensity Q encryptedHadamardRawDensity
    apply congrArg ((Fintype.card (BellPads v 1) : ℂ)⁻¹ * ·)
    apply Finset.sum_congr rfl
    intro P _
    let p j := (bellPads v 1 P j).1
    let q j := (bellPads v 1 P j).2
    have hp : (fun _ : Fin 1 => p 0) = p := funext fun j => congrArg p (Subsingleton.elim 0 j)
    have hq : (fun _ : Fin 1 => q 0) = q := funext fun j => congrArg q (Subsingleton.elim 0 j)
    have hRaw (a : RegisterBasis v n) (r : Ref) := attackedNativeHadamardAt_eq_attackedBellPairs π i
      (Function.update key i (p 0)) (q 0) second e f raw ψ a r
    have hCheck := decodeBellPairs_one v π p q raw b
    change (if decodeBell v π (p 0) (q 0) raw = some b then _ else 0) =
      (if decodeBellPairs v 1 π p q (fun _ => raw) = some (fun _ => b) then _ else 0)
    by_cases hGood : decodeBell v π (p 0) (q 0) raw = some b
    · rw [if_pos hGood, if_pos (hCheck.2 hGood), hRaw a r, hRaw a' s, Function.update_self,
        focusEncodedRegister_update, hp, hq]
    · rw [if_neg hGood, if_neg (fun h => hGood (hCheck.1 h))]
  rw [hDensity]
  unfold Q
  rw [encryptedHadamardRawDensity_eq _ _ _ _ _ _ _ _ _ _ he hf]
  let k' := Function.update key i (absorbLogicalFrame π second b.1 b.2)
  have hOut (a : RegisterBasis v n) (t : Ref) : encodeRegister v n π k' (logicalHadamardAt i ψ) a t =
      encrypt π (absorbLogicalFrame π second b.1 b.2) (encodeWithTraps v (logicalHadamard φ))
        (a i) ((fun j : Off i => a j.1),t) := by
    unfold k'
    rw [encodeRegister_focus v n π _ i, Function.update_self, focusEncodedRegister_update,
      focusEncodedRegister_hadamard]
  change (if MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f then
    (Fintype.card (BellRecord v) : ℂ)⁻¹ * ((4 : ℂ)⁻¹ *
      (encrypt π (absorbLogicalFrame π second b.1 b.2) (encodeWithTraps v (logicalHadamard φ))
        (a i) ((fun j : Off i => a j.1),r) *
          star (encrypt π (absorbLogicalFrame π second b.1 b.2) (encodeWithTraps v (logicalHadamard φ))
            (a' i) ((fun j : Off i => a' j.1),s)))) else 0) = _
  rw [← hOut a r, ← hOut a' s]

end QSampVerif.CCZInjection
