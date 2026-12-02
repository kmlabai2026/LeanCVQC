import Theorems.Lem_QSampVerif_TrapCodeXMeasurement

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix Classical

/-- The unnormalized branch after measuring a report and retaining only its decoded label. -/
noncomputable def reportDensity {Ω Ref β : Type*} [Fintype Ω]
    (decode : Ω → Option β) (f : Ω → Ref → ℂ) (b : β) (r s : Ref) : ℂ :=
  ∑ a ∈ Finset.univ.filter (fun a => decode a = some b), f a r * star (f a s)

/-- The total squared weight of the raw amplitudes assigned to one decoded label. -/
noncomputable def reportWeight {Ω β : Type*} [Fintype Ω]
    (decode : Ω → Option β) (scale : Ω → ℂ) (b : β) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a => decode a = some b), ‖scale a‖ ^ 2

theorem reportWeight_eq_sum_ite {Ω β : Type*} [Fintype Ω] [DecidableEq β]
    (decode : Ω → Option β) (scale : Ω → ℂ) (b : β) :
    reportWeight decode scale b =
      ∑ a, if decode a = some b then ‖scale a‖ ^ 2 else 0 := by
  rw [reportWeight, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : decode a = some b <;> simp [h]

/-- Erasing the raw record preserves coherence within the accepted logical branch. -/
theorem reportDensity_of_scalars {Ω Ref β : Type*} [Fintype Ω]
    (decode : Ω → Option β) (f : Ω → Ref → ℂ) (scale : Ω → ℂ) (ψ : β → Ref → ℂ)
    (b : β) (h : ∀ a, decode a = some b → ∀ r, f a r = scale a * ψ b r)
    (hscale : reportWeight decode scale b = 1)
    (r s : Ref) : reportDensity decode f b r s = ψ b r * star (ψ b s) := by
  unfold reportDensity
  unfold reportWeight at hscale
  calc
    _ = ∑ a ∈ Finset.univ.filter (fun a => decode a = some b),
        (↑(‖scale a‖ ^ 2) : ℂ) * (ψ b r * star (ψ b s)) := by
      apply Finset.sum_congr rfl
      intro a ha
      have ha' := (Finset.mem_filter.mp ha).2
      rw [h a ha' r, h a ha' s, star_mul]
      rw [Complex.sq_norm, ← Complex.mul_conj]
      change (scale a * ψ b r) * (star (ψ b s) * star (scale a)) =
        (scale a * star (scale a)) * (ψ b r * star (ψ b s))
      ring
    _ = _ := by rw [← Finset.sum_mul, ← Complex.ofReal_sum, hscale, Complex.ofReal_one, one_mul]

private theorem sign_norm (x : ZMod 2) : ‖sign x‖ = 1 := by
  have hx : x = 0 ∨ x = 1 := by decide +revert
  rcases hx with hx | hx <;> simp [hx, sign]

/-- Encryption permutes physical basis vectors and multiplies by unit phases. -/
theorem encrypt_preserves_weight {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (π : Equiv.Perm ι) (p : Pad ι) (ψ : BinaryWord ι → Ref → ℂ) (r : Ref) :
    (∑ a, ‖encrypt π p ψ a r‖ ^ 2) = ∑ a, ‖ψ a r‖ ^ 2 := by
  simp only [encrypt, norm_mul, sign_norm, one_mul]
  exact Equiv.sum_comp (unpadEquiv π p.x) (fun a => ‖ψ a r‖ ^ 2)

private theorem wordCard {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Fintype.card (BinaryWord ι) = 2 ^ Fintype.card ι := by
  simp only [BinaryWord, Fintype.card_fun, ZMod.card]

private theorem plusTrapScale_weight {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ‖plusTrapScale ι‖ ^ 2 * (Fintype.card (BinaryWord ι) : ℝ) = 1 := by
  have hroot : ‖(↑(Real.sqrt 2) : ℂ)⁻¹‖ ^ 2 = 1 / 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [plusTrapScale, norm_pow, ← pow_mul, mul_comm (Fintype.card ι) 2, pow_mul,
    hroot, wordCard, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
  norm_num

/-- Appending normalized zero and plus traps preserves Born weight. -/
theorem attachTraps_preserves_weight {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : BinaryWord ι → Ref → ℂ) (r : Ref) :
    (∑ a, ‖attachTraps ψ a r‖ ^ 2) = ∑ a, ‖ψ a r‖ ^ 2 := by
  let e := splitBlock ι
  rw [← Equiv.sum_comp e.symm (fun a => ‖attachTraps ψ a r‖ ^ 2)]
  simp only [Fintype.sum_prod_type, attachTraps, zeroTraps_iff]
  apply Finset.sum_congr rfl
  intro a _
  have he (z w : BinaryWord ι) : zeroPart (e.symm (a, z, w)) = z ∧
      dataPart (e.symm (a, z, w)) = a := by
    have h := e.apply_symm_apply (a, z, w)
    exact ⟨congrArg (fun p => p.2.1) h, congrArg Prod.fst h⟩
  simp only [(he _ _).1, (he _ _).2, apply_ite (fun u : ℂ => ‖u‖ ^ 2),
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, norm_mul, mul_pow]
  rw [← mul_assoc, mul_comm (Fintype.card (BinaryWord ι) : ℝ),
    plusTrapScale_weight, one_mul]

private theorem logicalState_weight (v : ℕ) (b : Bool) :
    (∑ a : BinaryWord (Fin (7 ^ v)),
      ‖(CSS.logicalState v b).ofLp (bitsOfZMod a)‖ ^ 2) = 1 := by
  rw [show (∑ a : BinaryWord (Fin (7 ^ v)),
        ‖(CSS.logicalState v b).ofLp (bitsOfZMod a)‖ ^ 2) =
      ∑ a, ‖(CSS.logicalState v b).ofLp a‖ ^ 2 from
      Equiv.sum_comp (bitsEquiv (7 ^ v)) (fun a => ‖(CSS.logicalState v b).ofLp a‖ ^ 2)]
  rw [← EuclideanSpace.norm_sq_eq, CSS.logicalState_norm, one_pow]

/-- The Steane encoding followed by appending ideal traps is an isometry on amplitudes. -/
theorem encodeWithTraps_preserves_weight {Ref : Type*} (v : ℕ) (ψ : Bool → Ref → ℂ) (r : Ref) :
    (∑ a, ‖encodeWithTraps v ψ a r‖ ^ 2) = ∑ b, ‖ψ b r‖ ^ 2 := by
  change (∑ a, ‖attachTraps
    (fun y t => ∑ b, (CSS.logicalState v b).ofLp (bitsOfZMod y) * ψ b t) a r‖ ^ 2) = _
  rw [attachTraps_preserves_weight]
  calc
    _ = ∑ a : BinaryWord (Fin (7 ^ v)), ∑ b : Bool,
        ‖(CSS.logicalState v b).ofLp (bitsOfZMod a)‖ ^ 2 * ‖ψ b r‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a ∈ binDual (Steane.checks v)
      · cases hparity : CSS.logicalParity a <;>
          simp [CSS.logicalState_amplitude, ha, hparity, mul_pow]
      · simp [CSS.logicalState_amplitude, ha]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [← Finset.sum_mul, logicalState_weight, one_mul]

private theorem character_sum_word {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : BinaryWord ι) :
    (∑ y : BinaryWord ι, sign (x ⬝ᵥ y)) =
      if x = 0 then (Fintype.card (BinaryWord ι) : ℂ) else 0 := by
  let e := Fintype.equivFin ι
  let f : BinaryWord ι ≃ BinaryWord (Fin (Fintype.card ι)) :=
    Equiv.arrowCongr e (Equiv.refl (ZMod 2))
  rw [Fintype.sum_equiv f _ (fun y => sign (f x ⬝ᵥ y)) gt]
  · rw [character_sum_all, ← Fintype.card_congr f]
    have hzero : f x = 0 ↔ x = 0 := by
      change f x = f 0 ↔ x = 0
      exact f.injective.eq_iff
    simp only [hzero]
  where
  gt (y) : sign (x ⬝ᵥ y) =
      sign ((Equiv.arrowCongr (Fintype.equivFin ι) (Equiv.refl (ZMod 2)) x) ⬝ᵥ
        (Equiv.arrowCongr (Fintype.equivFin ι) (Equiv.refl (ZMod 2)) y)) := by
    congr 1
    exact (Equiv.sum_comp (Fintype.equivFin ι).symm (fun i => x i * y i)).symm

private theorem sign_star (x : ZMod 2) : star (sign x) = sign x := by
  have hx : x = 0 ∨ x = 1 := by decide +revert
  rcases hx with hx | hx <;> simp [hx, sign]

private theorem word_add_eq_zero {ι : Type*} (x y : BinaryWord ι) : x + y = 0 ↔ x = y := by
  have h (a b : ZMod 2) : a + b = 0 ↔ a = b := by decide +revert
  rw [funext_iff, funext_iff]
  exact forall_congr' fun i => h (x i) (y i)

private theorem weight_mulVec {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hU : Uᴴ * U = 1) (ψ : α → ℂ) :
    (∑ a, ‖(U *ᵥ ψ) a‖ ^ 2) = ∑ a, ‖ψ a‖ ^ 2 := by
  have h (φ : α → ℂ) : (∑ a, ‖φ a‖ ^ 2) = (star φ ⬝ᵥ φ).re := by
    simp [dotProduct, Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow]
  rw [h, h, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU,
    Matrix.one_mulVec]

/-- The actual transversal X basis rotation is an isometry on arbitrary
physical packet amplitudes. -/
theorem physicalFourierMatrix_isometry {ι : Type*} [Fintype ι] [DecidableEq ι] :
    let U : Matrix (BinaryWord ι) (BinaryWord ι) ℂ := fun a b => plusTrapScale ι * sign (a ⬝ᵥ b)
    Uᴴ * U = 1 := by
  let U : Matrix (BinaryWord ι) (BinaryWord ι) ℂ := fun a b => plusTrapScale ι * sign (a ⬝ᵥ b)
  change Uᴴ * U = 1
  ext a b
  rw [Matrix.mul_apply]
  calc
    _ = (plusTrapScale ι * star (plusTrapScale ι)) * ∑ k : BinaryWord ι,
        sign ((a + b) ⬝ᵥ k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.conjTranspose_apply]
      change star (plusTrapScale ι * sign (k ⬝ᵥ a)) * (plusTrapScale ι * sign (k ⬝ᵥ b)) = _
      rw [star_mul, sign_star, add_dotProduct, sign_add, dotProduct_comm a k, dotProduct_comm b k]
      ring
    _ = _ := by
      simp only [character_sum_word (a + b), word_add_eq_zero, Matrix.one_apply]
      by_cases hab : a = b
      · simp only [if_pos hab]
        change plusTrapScale ι * (starRingEnd ℂ) (plusTrapScale ι) * _ = _
        rw [Complex.mul_conj, ← Complex.sq_norm, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
            plusTrapScale_weight, Complex.ofReal_one]
      · simp [hab]

/-- Measuring in the transversal X basis preserves total Born weight. -/
theorem fourier_preserves_weight {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : BinaryWord ι → Ref → ℂ) (r : Ref) :
    (∑ a, ‖fourier ψ a r‖ ^ 2) = ∑ a, ‖ψ a r‖ ^ 2 := by
  let U : Matrix (BinaryWord ι) (BinaryWord ι) ℂ := fun a b => plusTrapScale ι * sign (a ⬝ᵥ b)
  have hU : Uᴴ * U = 1 := physicalFourierMatrix_isometry
  have hv (a : BinaryWord ι) : (U *ᵥ (fun x => ψ x r)) a = fourier ψ a r := by
    simp only [Matrix.mulVec, dotProduct, U, fourier, Finset.mul_sum, mul_assoc]
  simpa only [hv] using weight_mulVec U hU (fun x => ψ x r)

/-- Scalar carried by a raw, accepted transversal Z-basis report. -/
noncomputable def zBranchScale (v : ℕ) (p : Pad (Fin 3 × Fin (7 ^ v)))
    (raw : Block (Fin (7 ^ v))) : ℂ :=
  sign (p.z ⬝ᵥ (raw + p.x)) * plusTrapScale (Fin (7 ^ v)) * CSS.logicalNormalization v

/-- A calibration amplitude with one certain decoded result determines its total raw weight. -/
theorem reportScalars_weight {Ω β : Type*} [Fintype Ω]
    (decode : Ω → Option β) (a scale : Ω → ℂ) (b : β)
    (ha : ∀ t, a t = if decode t = some b then scale t else 0)
    (ha' : (∑ t, ‖a t‖ ^ 2) = 1) :
    reportWeight decode scale b = 1 := by
  simpa only [reportWeight, ha, Finset.sum_filter, apply_ite (fun z : ℂ => ‖z‖ ^ 2),
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using ha'

/-- All accepted Z records decoding to the same bit have total squared scalar weight one. -/
theorem zBranchScale_weight (v : ℕ) (π : Equiv.Perm (Fin 3 × Fin (7 ^ v)))
    (p : Pad (Fin 3 × Fin (7 ^ v))) (b : Bool) :
    reportWeight (decodeRawZ (strictDecZ (Steane.checks v)) π p) (zBranchScale v p) b = 1 := by
  let ψ : Bool → Unit → ℂ := fun d _ => if d = b then 1 else 0
  refine reportScalars_weight _ (fun raw => encrypt π p (encodeWithTraps v ψ) raw ()) _ b ?_ ?_
  · intro raw
    rw [decodeRawZ_branch]
    cases h : decodeRawZ (strictDecZ (Steane.checks v)) π p raw <;> simp [ψ, zBranchScale]
  · rw [encrypt_preserves_weight, encodeWithTraps_preserves_weight]
    cases b <;> simp [ψ]

/-- All accepted X records decoding to the same bit have total squared scalar weight one. -/
theorem xBranchScale_weight (v : ℕ) (π : Equiv.Perm (Fin 3 × Fin (7 ^ v)))
    (p : Pad (Fin 3 × Fin (7 ^ v))) (b : Bool) :
    reportWeight (decodeRawX (strictDecX (Steane.checks v)) π p) (xBranchScale v p) b = 1 := by
  let ψ : Bool → Unit → ℂ := fun d _ => hadamard d b
  have hψ (d : Bool) : (∑ e, hadamard d e * ψ e ()) = if d = b then 1 else 0 := by
    change (hadamard * hadamard) d b = _
    rw [hadamard_mul_self, Matrix.one_apply]
  refine reportScalars_weight _
    (fun raw => fourier (encrypt π p (encodeWithTraps v ψ)) raw ()) _ b ?_ ?_
  · intro raw
    rw [decodeRawX_branch]
    cases h : decodeRawX (strictDecX (Steane.checks v)) π p raw with
    | none => simp
    | some d =>
      dsimp only
      rw [hψ]
      by_cases hd : d = b <;> simp [hd]
  · rw [fourier_preserves_weight, encrypt_preserves_weight, encodeWithTraps_preserves_weight]
    have hU : hadamardᴴ * hadamard = 1 := by
      rw [show hadamardᴴ = hadamard by
        ext a c
        cases a <;> cases c <;> simp [hadamard, Complex.conj_ofReal, ← Complex.ofReal_inv]]
      exact hadamard_mul_self
    have hcol (a) : (hadamard *ᵥ fun d => if d = b then 1 else 0) a = hadamard a b := by
      simp [Matrix.mulVec, dotProduct]
    have hnorm : (∑ d : Bool, ‖(if d = b then (1 : ℂ) else 0)‖ ^ 2) = 1 := by
      cases b <;> simp
    simpa only [ψ, hcol, hnorm] using weight_mulVec hadamard hU (fun d => if d = b then 1 else 0)

theorem reportDensity_decodeRawZ {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (p : Pad (Fin 3 × Fin (7 ^ v)))
    (ψ : Bool → Ref → ℂ) (b : Bool) (r s : Ref) :
    reportDensity (decodeRawZ (strictDecZ (Steane.checks v)) π p)
      (encrypt π p (encodeWithTraps v ψ)) b r s = ψ b r * star (ψ b s) := by
  refine reportDensity_of_scalars _ _ (zBranchScale v p) ψ b ?_ (zBranchScale_weight v π p b) r s
  intro raw hb t
  rw [decodeRawZ_branch, hb]
  rfl

theorem reportDensity_decodeRawX {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (p : Pad (Fin 3 × Fin (7 ^ v)))
    (ψ : Bool → Ref → ℂ) (b : Bool) (r s : Ref) :
    reportDensity (decodeRawX (strictDecX (Steane.checks v)) π p)
      (fourier (encrypt π p (encodeWithTraps v ψ))) b r s =
      (∑ d, hadamard b d * ψ d r) * star (∑ d, hadamard b d * ψ d s) := by
  refine reportDensity_of_scalars _ _ (xBranchScale v p)
    (fun b t => ∑ d, hadamard b d * ψ d t) b ?_ (xBranchScale_weight v π p b) r s
  intro raw hb t
  rw [decodeRawX_branch, hb]

end QSampVerif.TrapCode
