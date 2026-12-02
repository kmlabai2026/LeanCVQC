import Theorems.Lem_QSampVerif_CCZPhysicalGadgetMatrices
import Theorems.Lem_QSampVerif_CCZUseChronologicalPads

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode PauliBinary Distillation
open scoped Matrix Kronecker Classical

private abbrev PacketWidth (v : ℕ) := 3 * 7 ^ v
private abbrev BellWidth (v n : ℕ) := n * (PacketWidth v + PacketWidth v)
private abbrev BellWord (v n : ℕ) := Fin (BellWidth v n) → ZMod 2

/-- Flatten the physical reports in Bell-pair order, with X on the first packet
and Z on the second packet. -/
def packBellWords (v n : ℕ) : (Fin n → BellRecord v) ≃ BellWord v n := by
  let I : Fin (BellWidth v n) ≃ Fin n × Fin (PacketWidth v + PacketWidth v) :=
    finProdFinEquiv.symm
  let J : Fin (PacketWidth v + PacketWidth v) ≃ Fin (PacketWidth v) ⊕ Fin (PacketWidth v) :=
    finSumFinEquiv.symm
  let E := useReportWord v
  exact {
    toFun := fun p x => match J (I x).2 with
      | .inl j => E (p (I x).1).1 j
      | .inr j => E (p (I x).1).2 j
    invFun := fun p i =>
      (E.symm (fun j => p (I.symm (i,J.symm (.inl j)))),
        E.symm (fun j => p (I.symm (i,J.symm (.inr j)))))
    left_inv := by
      intro p
      funext i
      apply Prod.ext <;> simp
    right_inv := by
      intro p
      funext x
      cases h : J (I x).2 <;> simp [h] <;>
        rw [← h, Equiv.symm_apply_apply, Prod.eta, Equiv.symm_apply_apply] }

theorem packBellWords_add (v n : ℕ) (x y : Fin n → BellRecord v) :
    packBellWords v n (x + y) = packBellWords v n x + packBellWords v n y := by
  funext i
  unfold packBellWords
  dsimp only [Equiv.coe_fn_mk, Pi.add_apply]
  split <;> rfl

private def measurementPairs (v n : ℕ) (p q : Fin n → Pad (Positions v)) :
    Fin n → (Report v × Report v) × (Report v × Report v) :=
  fun i => useBellMeasuredPad v
    ((padComponents (Positions v)).symm (p i), (padComponents (Positions v)).symm (q i))

/-- The two computational-basis mask coordinates after the prescribed Bell CNOT
and its X/Z readout rotations. -/
def physicalBellWordPad (v n : ℕ) (p q : Fin n → Pad (Positions v)) : BellWord v n × BellWord v n :=
  let k := measurementPairs v n p q
  (packBellWords v n (fun i => ((k i).1.1,(k i).2.1)),
   packBellWords v n (fun i => ((k i).1.2,(k i).2.2)))

/-- The literal Bell readout matrix before its one-time pad is inserted at the
computational-word cut. The trap permutation is pushed into the row basis. -/
noncomputable def preparePhysicalBellRead {A C : Type*} [Fintype A] [DecidableEq A]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (P : Matrix ((Fin n → BellRecord v) × A) C ℂ) :
    Matrix (BellWord v n × A) C ℂ :=
  ((bellReadMatrix v n (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ⊗ₖ (1 : Matrix A A ℂ)) * P).submatrix
    (fun x => ((fun j => let b := (packBellWords v n).symm x.1 j
                        (b.1 ∘ π,b.2 ∘ π)),x.2)) id

theorem preparePhysicalBellRead_apply {A C : Type*} [Fintype A] [DecidableEq A] [Fintype C]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (P : Matrix ((Fin n → BellRecord v) × A) C ℂ)
    (ψ : C → ℂ) (raw : BellWord v n) (a : A) :
    (preparePhysicalBellRead v n π P *ᵥ ψ) (raw,a) =
      measureRawPairs v n (fun x b => (P *ᵥ ψ) (x,b))
        (fun j => let b := (packBellWords v n).symm raw j
                  (b.1 ∘ π,b.2 ∘ π)) a := by
  let φ : (Fin n → BellRecord v) → A × Unit → ℂ := fun w x => (P *ᵥ ψ) (w,x.1)
  let w : Fin n → BellRecord v := fun j =>
    let b := (packBellWords v n).symm raw j
    (b.1 ∘ π,b.2 ∘ π)
  let M := bellReadMatrix v n (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
  change (((M ⊗ₖ (1 : Matrix A A ℂ)) * P) *ᵥ ψ) (w,a) = _
  rw [← Matrix.mulVec_mulVec]
  exact (mulVec_tensoredIdentity M φ w a ()).trans
    (bellReadMatrix_clean v n (fun x b => (P *ᵥ ψ) (x,b)) w a)

private noncomputable def strictBellWords (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (b : Fin n → BellLabel) : Finset (BellWord v n) :=
  Finset.univ.filter fun y =>
    let r := (packBellWords v n).symm y
    ∀ i, MeasurementBasis.x.decode v π ⟨0,0⟩ (r i).1 = some (b i).1 ∧
      MeasurementBasis.z.decode v π ⟨0,0⟩ (r i).2 = some (b i).2

private theorem decodeBell_local (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (raw : BellRecord v) (b : BellLabel) :
    decodeBell v π p q raw = some b ↔
      MeasurementBasis.x.decode v π (cnotPadUpdate p q).1 raw.1 = some b.1 ∧
      MeasurementBasis.z.decode v π (cnotPadUpdate p q).2 raw.2 = some b.2 := by
  rcases b with ⟨b₁,b₂⟩
  unfold decodeBell MeasurementBasis.decode
  cases decodeRawX (strictDecX (Steane.checks v)) π (cnotPadUpdate p q).1 raw.1 <;>
    cases decodeRawZ (strictDecZ (Steane.checks v)) π (cnotPadUpdate p q).2 raw.2 <;> simp

private theorem decodeUnoriented_iff (basis : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Positions v)) (p : Pad (Positions v)) (a : Report v) (b : Bool) :
    basis.decode v π ⟨0,0⟩ (a + basis.flipMask p) = some b ↔
      basis.decode v π p a = some b := by
  have h := strictUseMeasurementWords_iff basis v π p a b
  have he : useReportWord v a + useReportWord v (basis.flipMask p) =
      useReportWord v (a + basis.flipMask p) := rfl
  simpa only [he, strictUseMeasurementWords, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.symm_apply_apply] using h

/-- Strict acceptance of the shifted computational word is exactly the actual
original decoded-label condition, for all prescribed X/Z reports together. -/
theorem physicalBellWordPad_accept (v n : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Fin n → Pad (Positions v)) (raw : Fin n → BellRecord v) (b : Fin n → BellLabel) :
    packBellWords v n raw + (physicalBellWordPad v n p q).1 ∈ strictBellWords v n π b ↔
      decodeBellPairs v n π p q raw = some b := by
  unfold physicalBellWordPad strictBellWords
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← packBellWords_add, Equiv.symm_apply_apply, decodeBellPairs_eq_some]
  refine forall_congr' fun i => ?_
  have h := useBellMeasuredPad_flips v
    ((padComponents (Positions v)).symm (p i)) ((padComponents (Positions v)).symm (q i))
  have h₁ : ((measurementPairs v n p q i).1).1 = (cnotPadUpdate (p i) (q i)).1.z := by
    simpa only [Equiv.apply_symm_apply, measurementPairs] using h.1
  have h₂ : ((measurementPairs v n p q i).2).1 = (cnotPadUpdate (p i) (q i)).2.x := by
    simpa only [Equiv.apply_symm_apply, measurementPairs] using h.2
  change (MeasurementBasis.x.decode v π ⟨0,0⟩ ((raw i).1 + (measurementPairs v n p q i).1.1)
      = some (b i).1 ∧
    MeasurementBasis.z.decode v π ⟨0,0⟩ ((raw i).2 + (measurementPairs v n p q i).2.1)
      = some (b i).2) ↔ _
  rw [h₁, h₂, decodeBell_local]
  exact and_congr (decodeUnoriented_iff .x v π _ _ _) (decodeUnoriented_iff .z v π _ _ _)

/-- The actual simultaneous Bell reads, in computational-word form for a fixed
raw report. The intervening ciphertext operation can act on arbitrary remaining
quantum registers and arbitrary private workspace. -/
noncomputable def physicalBellUseRound {A B C : Type*} [Fintype A] [DecidableEq A]
    (v n : ℕ) (π : Equiv.Perm (Positions v))
    (P : Matrix ((Fin n → BellRecord v) × A) C ℂ)
    (M : Matrix (BellWord v n × B) (BellWord v n × A) ℂ)
    (raw : Fin n → BellRecord v) (b : Fin n → BellLabel) :
    UseFreshRound C A B (BellWord v n) (BellWidth v n) where
  prepare := preparePhysicalBellRead v n π P
  attack := keepMeasuredWord M
  accept := fun _ => strictBellWords v n π b
  raw := packBellWords v n raw

private theorem scalePacketFourier {v : ℕ} {Ref : Type*} (a : ℂ)
    (ψ : Report v → Ref → ℂ) (raw : Report v) (r : Ref) :
    TrapCode.fourier (fun x t => a * ψ x t) raw r = a * TrapCode.fourier ψ raw r := by
  simp only [TrapCode.fourier, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Moving the two physical pads through a Bell CNOT and its two basis reads
gives exactly the ordered flip coordinates used by the native Bell round.
The original raw report stays fixed and both surviving phases are signs. -/
theorem measureRawPair_orientedPads {v : ℕ} {Ref : Type*}
    (π : Equiv.Perm (Positions v)) (p q : Pad (Positions v))
    (ψ : Report v → Report v → Ref → ℂ) (raw : BellRecord v) (r : Ref) :
    let h := cnotPadUpdate p q
    measureRawPair (encryptPair π p q ψ) raw r =
      (PauliBinary.sign (raw.1 ⬝ᵥ h.1.x) * PauliBinary.sign (h.2.z ⬝ᵥ (raw.2 + h.2.x))) *
        measureRawPair ψ (rawXIndex π h.1 raw.1, rawZIndex π h.2 raw.2) r := by
  dsimp only
  let p' := (cnotPadUpdate p q).1
  let q' := (cnotPadUpdate p q).2
  let z := PauliBinary.sign (q'.z ⬝ᵥ (raw.2 + q'.x))
  let φ a t := cnot ψ a (rawZIndex π q' raw.2) t
  change measureXZ (cnot (encryptPair π p q ψ)) raw.1 raw.2 r = _
  have hc : cnot (encryptPair π p q ψ) = encryptPair π p' q' (cnot ψ) := by
    funext a b t
    exact cnot_encryptPair π p q ψ a b t
  rw [hc]
  have h (a : Report v) (t : Ref) :
      encryptPair π p' q' (cnot ψ) a raw.2 t = z * encrypt π p' φ a t := by
    simp only [encryptPair, encrypt, PauliBinary.sign_add, z, φ]
    ring
  unfold measureXZ
  change TrapCode.fourier (fun a t => encryptPair π p' q' (cnot ψ) a raw.2 t) raw.1 r = _
  simp_rw [h]
  rw [scalePacketFourier, fourier_encrypt]
  change z * (PauliBinary.sign (raw.1 ⬝ᵥ p'.x) *
      measureRawPair ψ (rawXIndex π p' raw.1, rawZIndex π q' raw.2) r) = _
  ring

end QSampVerif.CCZInjection
