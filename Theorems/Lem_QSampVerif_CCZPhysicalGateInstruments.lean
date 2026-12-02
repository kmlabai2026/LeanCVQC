import Theorems.Lem_QSampVerif_CCZPhysicalGadgetMatrices
import Mathlib.Data.Matrix.Basis

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose PauliBinary
open scoped Classical Matrix

/-- Conjugate a density operator by a fixed, possibly rectangular, Kraus matrix. -/
def physicalConjugation {A B : Type*} [Fintype A] (K : Matrix B A ℂ) :
    Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun ρ := K * ρ * Kᴴ
  map_add' x y := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' a ρ := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem physicalConjugation_dyad {A B : Type*} [Fintype A] (K : Matrix B A ℂ) (ψ χ : A → ℂ) :
    physicalConjugation K (Matrix.vecMulVec ψ (star χ)) =
      Matrix.vecMulVec (K *ᵥ ψ) (star (K *ᵥ χ)) := by
  change K * Matrix.vecMulVec ψ (star χ) * Kᴴ = _
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

/-- Equality on all cross dyads suffices for equality of the finite-dimensional
linear quantum instruments, including their action on arbitrary mixed inputs. -/
theorem instrument_eq_of_dyads {A B : Type*} [Finite A] [DecidableEq A]
    (F G : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (h : ∀ ψ χ : A → ℂ, F (Matrix.vecMulVec ψ (star χ)) = G (Matrix.vecMulVec ψ (star χ))) : F = G := by
  apply LinearMap.ext
  intro ρ
  induction ρ using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hx hy => simp only [map_add, hx, hy]
  | h_std_basis i j x =>
      have he : Matrix.single i j x = x • Matrix.single i j (1 : ℂ) := by
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
      rw [he, Matrix.single_eq_single_vecMulVec_single, map_smul, map_smul]
      let u : A → ℂ := Pi.single i 1
      let v : A → ℂ := Pi.single j 1
      have hs : star v = v := by
        funext z
        simp only [Pi.star_apply, Pi.single_apply, v]
        split <;> simp
      change x • F (Matrix.vecMulVec u v) = x • G (Matrix.vecMulVec u v)
      rw [← hs, h]

/-- Exact encrypted trap-code encoder, viewed as an isometric ket matrix on the
single logical qubit before applying any ciphertext-only operation. -/
noncomputable def physicalLogicalPacketMatrix (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : Pad (Positions v)) : Matrix (Report v) Bool ℂ :=
  Matrix.of fun a b =>
    PauliBinary.sign (k.z ⬝ᵥ (a + k.x)) *
      if zeroTraps (rawZIndex π k a) then
        plusTrapScale (Fin (7 ^ v)) * (CSS.logicalState v b).ofLp
          (bitsOfZMod (dataPart (rawZIndex π k a)))
      else 0

theorem physicalLogicalPacketMatrix_apply {R : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (k : Pad (Positions v))
    (ψ : Bool → R → ℂ) (a : Report v) (r : R) :
    (physicalLogicalPacketMatrix v π k *ᵥ (ψ · r)) a =
      encrypt π k (encodeWithTraps v ψ) a r := by
  simp only [physicalLogicalPacketMatrix, Matrix.mulVec, Matrix.of_apply, dotProduct, encrypt, encodeWithTraps]
  by_cases h : zeroTraps (rawZIndex π k a)
  · simp only [h, if_true, Finset.mul_sum, mul_assoc]
  · simp [h]

/-- A physical encoding preserves the Born weight of arbitrary logical amplitudes. -/
theorem physicalLogicalPacketMatrix_weight {R : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (k : Pad (Positions v)) (ψ : Bool → R → ℂ) (r : R) :
    (∑ a, ‖(physicalLogicalPacketMatrix v π k *ᵥ (ψ · r)) a‖ ^ 2) = ∑ b, ‖ψ b r‖ ^ 2 := by
  simp only [physicalLogicalPacketMatrix_apply]
  rw [encrypt_preserves_weight, encodeWithTraps_preserves_weight]

/-- A compiled H branch with its physical report selected and its strict Bell
acceptance enforced. The two original measured pads remain explicit inputs. -/
noncomputable def physicalHadamardKraus (v : ℕ) (π : Equiv.Perm (Positions v))
    (k p q e f : Pad (Positions v)) (raw : BellRecord v) (b : BellLabel)
    : Matrix (Report v) Bool ℂ :=
  if decodeBellPairs v 1 π (fun _ => p) (fun _ => q) (fun _ => raw) = some (fun _ => b) then
    (physicalHadamardMatrix v π k p q e f).submatrix (fun w => ((fun _ => raw),w)) id
  else 0

private theorem physicalHadamardKraus_apply {R : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (k p q e f : Pad (Positions v)) (raw : BellRecord v) (b : BellLabel)
    (ψ : Bool → R → ℂ) (w : Report v) (r : R) :
    (physicalHadamardKraus v π k p q e f raw b *ᵥ (ψ · r)) w =
      if decodeBellPairs v 1 π (fun _ => p) (fun _ => q) (fun _ => raw) = some (fun _ => b) then
        attackedBellPairs v 1 π (fun _ => p) (fun _ => q) (fun _ => e) (fun _ => f)
          (fun a => hadamardMagicInput v π k ψ (a 0)) (fun _ => raw) (w,r)
      else 0 := by
  unfold physicalHadamardKraus
  split
  · exact physicalHadamardMatrix_apply v π k p q e f ψ (fun _ => raw) w r
  · simp only [Matrix.zero_mulVec, Pi.zero_apply]

/-- The actual encrypted H Kraus matrices give the correct retained linear instrument
on every input density, with its raw report kept and its endpoint key updated. -/
theorem physicalHadamardInstrument_eq (v : ℕ) (π : Equiv.Perm (Positions v))
    (k e f : Pad (Positions v)) (raw : BellRecord v) (b : BellLabel)
    (he : (MeasurementBasis.x.flipSupport e).card < 3 ^ v)
    (hf : (MeasurementBasis.z.flipSupport f).card < 3 ^ v) :
    ((Fintype.card (BellPads v 1) : ℂ)⁻¹ • ∑ C : BellPads v 1,
      let K := bellPads v 1 C 0
      physicalConjugation (physicalHadamardKraus v π k K.1 K.2 e f raw b)) =
      if MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f then
        ((Fintype.card (BellRecord v) : ℂ)⁻¹ * (4 : ℂ)⁻¹) •
          physicalConjugation (physicalLogicalPacketMatrix v π (absorbLogicalFrame π k b.1 b.2) *
            (hadamard : Matrix Bool Bool ℂ))
      else 0 := by
  apply instrument_eq_of_dyads
  intro ψ χ
  let η (x r : Bool) := if r then χ x else ψ x
  have hη₀ : (η · false) = ψ := rfl
  have hη₁ : (η · true) = χ := rfl
  ext u w
  have h := encryptedHadamardRawDensity_eq v π k η e f raw b (u,false) (w,true) he hf
  unfold encryptedHadamardRawDensity at h
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, Matrix.smul_apply, Matrix.sum_apply,
    physicalConjugation_dyad, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  let p (C : BellPads v 1) := (bellPads v 1 C 0).1
  let q (C : BellPads v 1) := (bellPads v 1 C 0).2
  have hk (K : BellPads v 1) :
      ((physicalHadamardKraus v π k (p K) (q K) e f raw b *ᵥ ψ) u) *
        star ((physicalHadamardKraus v π k (p K) (q K) e f raw b *ᵥ χ) w) =
        (let H := attackedBellPairs v 1 π (fun _ => p K) (fun _ => q K) (fun _ => e)
          (fun _ => f) (fun a => hadamardMagicInput v π k η (a 0)) (fun _ => raw)
         if decodeBellPairs v 1 π (fun _ => p K) (fun _ => q K) (fun _ => raw) = some (fun _ => b)
         then H (u,false) * star (H (w,true)) else 0) := by
    rw [← hη₀, ← hη₁, physicalHadamardKraus_apply, physicalHadamardKraus_apply]
    split <;> simp_all
  have hSum : (∑ C : BellPads v 1,
      ((physicalHadamardKraus v π k (p C) (q C) e f raw b *ᵥ ψ) u) *
        star ((physicalHadamardKraus v π k (p C) (q C) e f raw b *ᵥ χ) w)) =
      ∑ C : BellPads v 1,
        let pp := fun i : Fin 1 => (bellPads v 1 C i).1
        let qq := fun i : Fin 1 => (bellPads v 1 C i).2
        let H := attackedBellPairs v 1 π pp qq (fun _ => e)
          (fun _ => f) (fun a => hadamardMagicInput v π k η (a 0)) (fun _ => raw)
        if decodeBellPairs v 1 π pp qq (fun _ => raw) = some (fun _ => b)
        then H (u,false) * star (H (w,true)) else 0 := by
    apply Finset.sum_congr rfl
    intro C _
    have hp : (fun i : Fin 1 => (bellPads v 1 C i).1) = fun _ => p C := by
      funext i
      rw [Subsingleton.elim i 0]
    have hq : (fun i : Fin 1 => (bellPads v 1 C i).2) = fun _ => q C := by
      funext i
      rw [Subsingleton.elim i 0]
    dsimp only
    rw [hp, hq]
    exact hk C
  rw [hSum]
  by_cases hp : MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f
  · rw [if_pos hp] at h ⊢
    simp only [LinearMap.smul_apply, Matrix.smul_apply, physicalConjugation_dyad,
      Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, ← Matrix.mulVec_mulVec]
    have hφ (r : Bool) (x : Report v) :
      (physicalLogicalPacketMatrix v π (absorbLogicalFrame π k b.1 b.2) *ᵥ
        ((hadamard : Matrix Bool Bool ℂ) *ᵥ (η · r))) x =
        encrypt π (absorbLogicalFrame π k b.1 b.2)
          (encodeWithTraps v (fun z t => ∑ d, hadamard z d * η d t)) x r := by
      exact physicalLogicalPacketMatrix_apply v π _ (fun z t => ∑ d, hadamard z d * η d t) x r
    have h₀ := hφ false u
    have h₁ := hφ true w
    rw [hη₀] at h₀
    rw [hη₁] at h₁
    rw [h₀, h₁]
    simpa only [p, q, mul_assoc] using h
  · rw [if_neg hp] at h ⊢
    simpa only [LinearMap.zero_apply, Matrix.zero_apply, p, q] using h

end QSampVerif.CCZInjection
