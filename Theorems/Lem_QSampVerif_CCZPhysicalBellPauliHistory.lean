import Theorems.Lem_QSampVerif_CCZPhysicalBellReplay

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode PauliBinary Distillation
open scoped Matrix Classical

/-- A fixed physical Pauli after each transversal CNOT flips the raw X report
by its Z word and the raw Z report by its X word. -/
def shiftBellFaultReports {v n : ℕ} (e f : Fin n → Pad (Positions v))
    (raw : Fin n → BellRecord v) : Fin n → BellRecord v :=
  raw + fun i => ((e i).z, (f i).x)

/-- Apply the actual transversal Bell circuit with a fixed physical Pauli to
arbitrary incoming physical packets, including states outside the code. -/
noncomputable def attackedPhysicalBellPackets {Ref : Type*} (v n : ℕ)
    (e f : Fin n → Pad (Positions v)) (φ : (Fin n → BellRecord v) → Ref → ℂ)
    (raw : Fin n → BellRecord v) (r : Ref) : ℂ :=
  (bellReadMatrix v n e f *ᵥ (φ · r)) raw

theorem attackedPhysicalBellPackets_encoded {Ref : Type*} (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (p q e f : Fin n → Pad (Positions v))
    (ψ : (Fin n → BellLabel) → Ref → ℂ) (raw : Fin n → BellRecord v) (r : Ref) :
    attackedPhysicalBellPackets v n e f (encodeBellPairs v n π p q ψ) raw r =
      attackedBellPairs v n π p q e f ψ raw r := by
  unfold attackedPhysicalBellPackets
  have h : (encodeBellPairs v n π p q ψ · r) = bellPacketMatrix v n π p q *ᵥ (ψ · r) :=
    (funext fun a => bellPacketMatrix_apply v n π p q ψ a r).symm
  rw [h, Matrix.mulVec_mulVec]
  exact bellReadMatrix_mul_bellPacketMatrix v n π p q e f ψ raw r

/-- Exact branch covariance of the physical Bell preparation and measurement
with a fixed post-CNOT Pauli history and all original keys retained. -/
theorem attackedPhysicalBellPackets_shiftReports {Ref : Type*} (v n : ℕ)
    (e f : Fin n → Pad (Positions v))
    (φ : (Fin n → BellRecord v) → Ref → ℂ) (raw : Fin n → BellRecord v) (r : Ref) :
    attackedPhysicalBellPackets v n e f φ raw r =
      (∏ i, PauliBinary.sign ((raw i).1 ⬝ᵥ (e i).x) *
        PauliBinary.sign ((f i).z ⬝ᵥ ((raw i).2 + (f i).x))) *
      measureRawPairs v n φ (shiftBellFaultReports e f raw) r := by
  rw [attackedPhysicalBellPackets, bellReadMatrix_apply]
  let E : (Fin n → Report v) ≃ (Fin n → Report v) :=
    Equiv.piCongrRight (fun i => unpadEquiv (Equiv.refl _) (e i).x)
  let D : ℂ := plusTrapScale (Positions v)
  let s i := PauliBinary.sign ((raw i).1 ⬝ᵥ (e i).x) *
    PauliBinary.sign ((f i).z ⬝ᵥ ((raw i).2 + (f i).x))
  change (∑ a : Fin n → Report v,
      (∏ i, D * PauliBinary.sign ((raw i).1 ⬝ᵥ a i) *
        PauliBinary.sign ((e i).z ⬝ᵥ (a i + (e i).x) + (f i).z ⬝ᵥ ((raw i).2 + (f i).x))) *
        φ (fun i => (a i + (e i).x, ((raw i).2 + (f i).x) + (a i + (e i).x))) r) =
    (∏ i, s i) * (∑ a : Fin n → Report v,
      (∏ i, D * PauliBinary.sign (((raw i).1 + (e i).z) ⬝ᵥ a i)) *
        φ (fun i => (a i, ((raw i).2 + (f i).x) + a i)) r)
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv E _ _ fun a => ?_
  change (∏ i, D * PauliBinary.sign ((raw i).1 ⬝ᵥ a i) *
        PauliBinary.sign ((e i).z ⬝ᵥ (a i + (e i).x) + (f i).z ⬝ᵥ ((raw i).2 + (f i).x))) *
        φ (fun i => (a i + (e i).x, ((raw i).2 + (f i).x) + (a i + (e i).x))) r =
    (∏ i, s i) * ((∏ i, D * PauliBinary.sign (((raw i).1 + (e i).z) ⬝ᵥ (a i + (e i).x))) *
      φ (fun i => (a i + (e i).x, ((raw i).2 + (f i).x) + (a i + (e i).x))) r)
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  apply congrArg (· * φ (fun i => (a i + (e i).x, ((raw i).2 + (f i).x) + (a i + (e i).x))) r)
  apply Finset.prod_congr rfl
  intro i _
  let a₀ := (raw i).1 ⬝ᵥ a i
  let x := (raw i).1 ⬝ᵥ (e i).x
  let z := (e i).z ⬝ᵥ (a i + (e i).x)
  let c := (f i).z ⬝ᵥ ((raw i).2 + (f i).x)
  let native := ((raw i).1 + (e i).z) ⬝ᵥ (a i + (e i).x)
  have hnative : native = a₀ + x + z := by
    dsimp only [native, a₀, x, z]
    rw [add_dotProduct, dotProduct_add (raw i).1]
  change (D * PauliBinary.sign a₀) * PauliBinary.sign (z + c) =
    (PauliBinary.sign x * PauliBinary.sign c) * (D * PauliBinary.sign native)
  rw [hnative]
  exact bellFourierPhase_move D a₀ x z c

/-- Exact branch covariance of the physical Bell preparation and measurement
with a fixed post-CNOT Pauli history and all original keys retained. -/
theorem attackedBellPairs_shiftReports {Ref : Type*} (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (p q e f : Fin n → Pad (Positions v))
    (ψ : (Fin n → BellLabel) → Ref → ℂ) (raw : Fin n → BellRecord v) (r : Ref) :
    attackedBellPairs v n π p q e f ψ raw r =
      (∏ i, PauliBinary.sign ((raw i).1 ⬝ᵥ (e i).x) *
        PauliBinary.sign ((f i).z ⬝ᵥ ((raw i).2 + (f i).x))) *
      measureRawPairs v n (encodeBellPairs v n π p q ψ) (shiftBellFaultReports e f raw) r := by
  rw [← attackedPhysicalBellPackets_encoded, attackedPhysicalBellPackets_shiftReports]

/-- Pack the post-CNOT Paulis in the computational basis used by the
physical Bell cut, including the Fourier swap on its first endpoint. -/
def bellFaultWord (v n : ℕ) (e f : Fin n → Pad (Positions v)) :=
  (packBellWords v n (fun i => ((e i).z, (f i).x)),
   packBellWords v n (fun i => ((e i).x, (f i).z)))

/-- The physical post-CNOT Pauli table indexes the computational Pauli
expansion bijectively, including the signs discarded from report values. -/
def bellFaultWordEquiv (v n : ℕ) :
    ((Fin n → Pad (Positions v)) × (Fin n → Pad (Positions v))) ≃
      ((Fin (n * (3 * 7 ^ v + 3 * 7 ^ v)) → ZMod 2) ×
        (Fin (n * (3 * 7 ^ v + 3 * 7 ^ v)) → ZMod 2)) where
  toFun k := bellFaultWord v n k.1 k.2
  invFun w :=
    let x := (packBellWords v n).symm w.1
    let z := (packBellWords v n).symm w.2
    (fun i => ⟨(z i).1, (x i).1⟩, fun i => ⟨(x i).2, (z i).2⟩)
  left_inv k := by
    rcases k with ⟨e,f⟩
    simp only [bellFaultWord, Equiv.symm_apply_apply]
  right_inv w := by
    apply Prod.ext
    · change packBellWords v n (fun i => (((packBellWords v n).symm w.1 i).1,
        ((packBellWords v n).symm w.1 i).2)) = w.1
      simpa only [Prod.eta] using (packBellWords v n).apply_symm_apply w.1
    · change packBellWords v n (fun i => (((packBellWords v n).symm w.2 i).1,
        ((packBellWords v n).symm w.2 i).2)) = w.2
      simpa only [Prod.eta] using (packBellWords v n).apply_symm_apply w.2

/-- A fixed term of the measured Pauli expansion keeps the original
report coordinate and applies the same output residual to all amplitudes of
the corresponding shifted physical Bell readout. -/
theorem physicalBellRead_decodedPauli_amplitude {A B C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (P : Matrix ((Fin n → BellRecord v) × A) C ℂ)
    (p q e f : Fin n → Pad (Positions v)) (raw : Fin n → BellRecord v)
    (R : Matrix B A ℂ) (ψ : C → ℂ) (b : B) :
    let y := packBellWords v n raw + (physicalBellWordPad v n p q).1
    let fault := bellFaultWord v n e f
    ((retainedDecodedPauliBranch (fun _ => R) y fault * preparePhysicalBellRead v n π P) *ᵥ ψ) b =
      PauliBinary.sign (fault.2 ⬝ᵥ (y + fault.1)) *
        (R *ᵥ (fun a => measureRawPairs v n (fun x s => (P *ᵥ ψ) (x,s))
          (orientBellReports π p q (shiftBellFaultReports e f raw)) a)) b := by
  dsimp only
  let y := packBellWords v n raw + (physicalBellWordPad v n p q).1
  let fault := bellFaultWord v n e f
  let a := y + fault.1
  let V := preparePhysicalBellRead v n π P *ᵥ ψ
  change ((retainedDecodedPauliBranch (fun _ => R) y fault * preparePhysicalBellRead v n π P) *ᵥ ψ) b = _
  rw [← Matrix.mulVec_mulVec]
  have hcoord : a = packBellWords v n (shiftBellFaultReports e f raw) + (physicalBellWordPad v n p q).1 := by
    unfold a y fault bellFaultWord shiftBellFaultReports
    rw [packBellWords_add]
    abel
  have hRead (s : A) : V (a,s) = measureRawPairs v n (fun x s => (P *ᵥ ψ) (x,s))
      (orientBellReports π p q (shiftBellFaultReports e f raw)) s := by
    unfold V
    rw [hcoord, preparePhysicalBellRead_apply, physicalBellWordPad_orient]
  simp only [Matrix.mulVec, dotProduct, retainedDecodedPauliBranch, Matrix.of_apply,
    Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  change (PauliBinary.sign (fault.2 ⬝ᵥ a) * R b s) * V (a,s) = _
  rw [hRead, mul_assoc]
  rfl

private theorem bellPhase_pairProduct_unit {I : Type*} [Fintype I] (x z : I → ZMod 2) :
    (∏ i, PauliBinary.sign (x i) * PauliBinary.sign (z i)) *
      star (∏ i, PauliBinary.sign (x i) * PauliBinary.sign (z i)) = 1 := by
  rw [star_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  rw [star_mul, show ∀ a b : ℂ, a * b * (star b * star a) = (a * star a) * (b * star b) by
    intros; ring, bellPhase_unit, bellPhase_unit, one_mul]

private theorem bellMulVec_scale {A B : Type*} [Fintype A]
    (R : Matrix B A ℂ) (s : ℂ) (f : A → ℂ) (b : B) :
    (R *ᵥ (fun x => s * f x)) b = s * (R *ᵥ f) b := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- A fixed term of the measured Pauli expansion acts by the literal physical
Bell circuit with that Pauli, even on arbitrary malformed input packets. Both
halves of the density retain the same arbitrary surviving residual. -/
theorem physicalBellRead_decodedPauli_packets {A B C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (P : Matrix ((Fin n → BellRecord v) × A) C ℂ)
    (p q e f : Fin n → Pad (Positions v)) (raw : Fin n → BellRecord v)
    (R : Matrix B A ℂ) (ψ χ : C → ℂ) :
    let y := packBellWords v n raw + (physicalBellWordPad v n p q).1
    let fault := bellFaultWord v n e f
    let K := retainedDecodedPauliBranch (fun _ => R) y fault * preparePhysicalBellRead v n π P
    let F (u : C → ℂ) := R *ᵥ attackedPhysicalBellPackets v n e f
      (encryptBellPackets v n π p q (fun x a => (P *ᵥ u) (x,a))) raw
    K * Matrix.vecMulVec ψ (star χ) * Kᴴ = Matrix.vecMulVec (F ψ) (star (F χ)) := by
  dsimp only
  let y := packBellWords v n raw + (physicalBellWordPad v n p q).1
  let fault := bellFaultWord v n e f
  let K := retainedDecodedPauliBranch (fun _ => R) y fault * preparePhysicalBellRead v n π P
  let F (u : C → ℂ) := R *ᵥ attackedPhysicalBellPackets v n e f
    (encryptBellPackets v n π p q (fun x a => (P *ᵥ u) (x,a))) raw
  let shifted := shiftBellFaultReports e f raw
  let Q (u : C → ℂ) := measureRawPairs v n (fun x a => (P *ᵥ u) (x,a)) (orientBellReports π p q shifted)
  let s := PauliBinary.sign (fault.2 ⬝ᵥ (y + fault.1))
  let t := ∏ i, PauliBinary.sign ((raw i).1 ⬝ᵥ (e i).x) *
    PauliBinary.sign ((f i).z ⬝ᵥ ((raw i).2 + (f i).x))
  let k i := cnotPadUpdate (p i) (q i)
  let w := ∏ i, PauliBinary.sign ((shifted i).1 ⬝ᵥ (k i).1.x) *
    PauliBinary.sign ((k i).2.z ⬝ᵥ ((shifted i).2 + (k i).2.x))
  have hK (u : C → ℂ) (b : B) : (K *ᵥ u) b = s * (R *ᵥ Q u) b :=
    physicalBellRead_decodedPauli_amplitude v n π P p q e f raw R u b
  have hF (u : C → ℂ) (b : B) : F u b = (t * w) * (R *ᵥ Q u) b := by
    have hLogical (a : A) : attackedPhysicalBellPackets v n e f
        (encryptBellPackets v n π p q (fun x a => (P *ᵥ u) (x,a))) raw a = (t * w) * Q u a := by
      rw [attackedPhysicalBellPackets_shiftReports, measureRawPairs_orientedPads]
      change t * (w * Q u a) = _
      rw [mul_assoc]
    unfold F
    rw [funext hLogical, bellMulVec_scale]
  have hs : s * star s = 1 := bellPhase_unit _
  have ht : t * star t = 1 := bellPhase_pairProduct_unit _ _
  have hw : w * star w = 1 := bellPhase_pairProduct_unit _ _
  have htw : (t * w) * star (t * w) = 1 := by
    rw [star_mul, show ∀ a b : ℂ, a * b * (star b * star a) = (a * star a) * (b * star b) by
      intros; ring, ht, hw, one_mul]
  change K * Matrix.vecMulVec ψ (star χ) * Kᴴ = Matrix.vecMulVec (F ψ) (star (F χ))
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  ext b d
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, hK, hF]
  rw [show ∀ a b c : ℂ, (a * b) * star (a * c) = (a * star a) * (b * star c) by
    intros; rw [star_mul]; ring, hs,
    show ∀ a b c : ℂ, (a * b) * star (a * c) = (a * star a) * (b * star c) by
      intros; rw [star_mul]; ring, htw, one_mul]

/-- The fixed term of the twirled physical Bell cut is exactly the original
post-CNOT Pauli-history instrument on encoded packets, including all cross
terms. The same arbitrary ciphertext residual is left on the output. -/
theorem physicalBellRead_decodedPauli_dyad {A B C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (P : Matrix ((Fin n → BellRecord v) × A) C ℂ)
    (p q e f : Fin n → Pad (Positions v)) (raw : Fin n → BellRecord v)
    (R : Matrix B A ℂ) (ψ χ : C → ℂ) (η ξ : (Fin n → BellLabel) → A → ℂ)
    (hψ : ∀ x a, (P *ᵥ ψ) (x,a) =
      encodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) η x a)
    (hχ : ∀ x a, (P *ᵥ χ) (x,a) =
      encodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ξ x a) :
    let y := packBellWords v n raw + (physicalBellWordPad v n p q).1
    let fault := bellFaultWord v n e f
    let K := retainedDecodedPauliBranch (fun _ => R) y fault * preparePhysicalBellRead v n π P
    let F (u : (Fin n → BellLabel) → A → ℂ) :=
      R *ᵥ (attackedBellPairs v n π p q e f u raw)
    K * Matrix.vecMulVec ψ (star χ) * Kᴴ = Matrix.vecMulVec (F η) (star (F ξ)) := by
  have hψ' : (fun x a => (P *ᵥ ψ) (x,a)) =
      encodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) η :=
    funext fun x => funext (hψ x)
  have hχ' : (fun x a => (P *ᵥ χ) (x,a)) =
      encodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ξ :=
    funext fun x => funext (hχ x)
  have h := physicalBellRead_decodedPauli_packets v n π P p q e f raw R ψ χ
  dsimp only at h ⊢
  have hRead (u : (Fin n → BellLabel) → A → ℂ) :
      attackedPhysicalBellPackets v n e f (encodeBellPairs v n π p q u) raw =
        attackedBellPairs v n π p q e f u raw :=
    funext fun a => attackedPhysicalBellPackets_encoded v n π p q e f u raw a
  simpa only [hψ', hχ', encryptBellPackets_encode, hRead] using h

end QSampVerif.CCZInjection
