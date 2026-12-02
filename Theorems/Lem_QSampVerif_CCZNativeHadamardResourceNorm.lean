import Theorems.Lem_QSampVerif_CCZNativeHadamardTwirl

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open TrapCode PauliBinary
open scoped Matrix Classical

/-- The prepared H resource remains normalized when only its live output
endpoint has already been encrypted. -/
theorem hadamardOutputResource_weight (v : ℕ) (π : Equiv.Perm (Positions v)) (second : Pad (Positions v)) :
    (∑ s : BellRecord v, ‖hadamardOutputResource v π second s.1 s.2‖ ^ 2) = 1 := by
  let S (i : Bool) (b : Report v) := encrypt π second
    (encodeWithTraps v (fun j (_ : Unit) => Distillation.hadamardPair i j)) b ()
  have hEntry (a b : Report v) : hadamardOutputResource v π second a b =
      encodeWithTraps v (fun i (_ : Unit) => S i b) a () := by
    let p : Pad (Positions v) := ⟨0,0⟩
    let a₀ := a ∘ π.symm
    have hi : rawZIndex π p a₀ = a := by
      funext i
      simp [p, a₀, rawZIndex]
    have h := encryptPair_attachTrapsPair v π p second
      (fun ij (_ : Unit) => Distillation.hadamardPair ij.1 ij.2) a₀ b ()
    change encryptedHadamardResource v π p second a₀ b =
      encrypt π p (encodeWithTraps v (fun i (_ : Unit) => S i b)) a₀ () at h
    rw [encryptedHadamardResource_outputOnly, hi] at h
    change PauliBinary.sign (0 ⬝ᵥ (a₀ + 0)) * hadamardOutputResource v π second a b =
      PauliBinary.sign (0 ⬝ᵥ (a₀ + 0)) * encodeWithTraps v (fun i (_ : Unit) => S i b) (rawZIndex π p a₀) () at h
    simpa only [zero_dotProduct, PauliBinary.sign_zero, one_mul, hi] using h
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [hEntry, encodeWithTraps_preserves_weight]
  rw [Finset.sum_comm]
  simp only [S, encrypt_preserves_weight, encodeWithTraps_preserves_weight, Fintype.sum_bool]
  norm_num [Distillation.hadamardPair, norm_div]

private abbrev LiveBasis (v n : ℕ) (Ref : Type*) := RegisterBasis v n × Ref

private def hadamardPreparationCoordinates (v n : ℕ) (i : Fin n) (Ref : Type*) :
    ((Fin 1 → BellRecord v) × LiveBasis v n Ref) ≃ BellRecord v × LiveBasis v n Ref where
  toFun x := (((x.1 0).2,x.2.1 i),(Function.update x.2.1 i (x.1 0).1,x.2.2))
  invFun x := (fun _ => (x.2.1 i,x.1.1),(Function.update x.2.1 i x.1.2,x.2.2))
  left_inv p := by
    rcases p with ⟨w,a,r⟩
    apply Prod.ext
    · funext j
      have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
      subst j
      simp only [Function.update_self, Prod.eta]
    · apply Prod.ext
      · simp only [Function.update_idem, Function.update_eq_self]
      · rfl
  right_inv w := by
    rcases w with ⟨p,a,r⟩
    apply Prod.ext
    · simp only [Function.update_self, Prod.eta]
    · apply Prod.ext
      · simp only [Function.update_idem, Function.update_eq_self]
      · rfl

/-- Loading the literal native H resource, with the live output endpoint key
already applied, preserves the joint norm on arbitrary incoming ciphertext. -/
theorem nativeHadamardPreparation_isometry {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n) (second : Pad (Positions v)) :
    (nativeHadamardPreparation v n π i second Ref)ᴴ * nativeHadamardPreparation v n π i second Ref = 1 := by
  let φ (a : BellRecord v) := hadamardOutputResource v π second a.1 a.2
  let J : Matrix (BellRecord v × LiveBasis v n Ref) (LiveBasis v n Ref) ℂ := terminalWorkspaceInclusion φ
  let E := hadamardPreparationCoordinates v n i Ref
  have hφ : (∑ z, star (φ z) * φ z) = 1 := by
    have h (a : ℂ) : star a * a = (↑(‖a‖ ^ 2) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [h, ← Complex.ofReal_sum]
    rw [show (∑ z, ‖φ z‖ ^ 2) = 1 from hadamardOutputResource_weight v π second, Complex.ofReal_one]
  have hJ : Jᴴ * J = 1 := terminalWorkspaceInclusion_isometry φ hφ
  have h : nativeHadamardPreparation v n π i second Ref = J.submatrix E id := by
    ext w x
    simp only [nativeHadamardPreparation, J, terminalWorkspaceInclusion, Matrix.submatrix_apply,
      Matrix.of_apply, id_eq, E, hadamardPreparationCoordinates, Equiv.coe_fn_mk, φ, eq_comm]
    by_cases hEq : x = (Function.update w.2.1 i (w.1 0).1,w.2.2) <;> simp only [hEq, if_true, if_false]
  rw [h, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, hJ]

end QSampVerif.CCZInjection
