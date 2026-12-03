import Theorems.Lem_QSampVerif_ExtendedPauliSignFlag

set_option autoImplicit false

namespace QSampVerif.ExtendedPauli

open QAlgorithms PauliBinary
open scoped Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2

variable {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
variable (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdj : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1)

noncomputable def branchPhase (flag : Bool) : ℂ := Complex.I * (if flag then -1 else 1)

private theorem signFlaggedExtract_block (ψ : D → ℂ) (k : Word n) (u : Bool × (Word n × D)) :
    (signFlaggedExtract ρ hAdj hCentral).mulVec ψ (k, u) =
      (flaggedExtract ρ hAdj hCentral).mulVec ((axisSignSpace ρ hAdj hCentral k).mulVec ψ) u := by
  rw [Matrix.mulVec_mulVec]
  rfl

private theorem axisSignSpace_mulVec_commute (k : Word n) (g : ExtendedPauli n) (ψ : D → ℂ) :
    (axisSignSpace ρ hAdj hCentral k).mulVec ((ρ g).mulVec ψ) =
      (ρ g).mulVec ((axisSignSpace ρ hAdj hCentral k).mulVec ψ) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (axisSignSpace_commutes_rep ρ hAdj hCentral k g).eq]

theorem signFlaggedExtract_X (a k y : Word n) (b : Bool) (i : D) (ψ : D → ℂ) :
    (signFlaggedExtract ρ hAdj hCentral).mulVec ((ρ (xWord (bitsOfZMod a))).mulVec ψ) (k, b, y, i) =
      (signFlaggedExtract ρ hAdj hCentral).mulVec ψ (k, b, y + a, i) := by
  rw [signFlaggedExtract_block, signFlaggedExtract_block, axisSignSpace_mulVec_commute, flaggedExtract_X]

theorem signFlaggedExtract_Z (a k y : Word n) (b : Bool) (i : D) (ψ : D → ℂ) :
    (signFlaggedExtract ρ hAdj hCentral).mulVec ((ρ (zWord (bitsOfZMod a))).mulVec ψ) (k, b, y, i) =
      sign (a ⬝ᵥ y) * (signFlaggedExtract ρ hAdj hCentral).mulVec ψ (k, b, y, i) := by
  rw [signFlaggedExtract_block, signFlaggedExtract_block, axisSignSpace_mulVec_commute, flaggedExtract_Z]

theorem signFlaggedExtract_central (k y : Word n) (b : Bool) (i : D) (ψ : D → ℂ) :
    (signFlaggedExtract ρ hAdj hCentral).mulVec ((ρ (central n 1)).mulVec ψ) (k, b, y, i) =
      branchPhase b * (signFlaggedExtract ρ hAdj hCentral).mulVec ψ (k, b, y, i) := by
  rw [signFlaggedExtract_block, signFlaggedExtract_block, axisSignSpace_mulVec_commute]
  exact flaggedExtract_central _ _ _ _ _

theorem signFlaggedExtract_central_pow (m : ℕ) (k y : Word n) (b : Bool) (i : D) (ψ : D → ℂ) :
    (signFlaggedExtract ρ hAdj hCentral).mulVec ((ρ (central n (m : ZMod 4))).mulVec ψ) (k, b, y, i) =
      branchPhase b ^ m * (signFlaggedExtract ρ hAdj hCentral).mulVec ψ (k, b, y, i) := by
  induction m with
  | zero =>
    change (signFlaggedExtract ρ hAdj hCentral).mulVec ((ρ 1).mulVec ψ) (k, b, y, i) = _
    simp
  | succ m ih =>
    have hc : central n ((m + 1 : ℕ) : ZMod 4) = central n 1 * central n (m : ZMod 4) := by
      rw [central_mul, Nat.cast_add, Nat.cast_one, add_comm]
    rw [hc, map_mul, ← Matrix.mulVec_mulVec, signFlaggedExtract_central, ih, pow_succ']
    ring

private theorem bits_single_eq_mask (j : Fin n) :
    bitsOfZMod (Pi.single j 1 : Word n) = axisMask j := by
  funext t
  by_cases h : t = j
  · subst t
    simp [bitsOfZMod, axisMask]
  · simp [bitsOfZMod, axisMask, h]

/-- Nonzero entry in one output row of the canonical G axis, including the
conjugate branch when the central flag selects it. -/
noncomputable def canonicalGEntry (b : Bool) (output : ZMod 2) : ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) * (1 + branchPhase b * sign (output + 1))

theorem signFlaggedExtract_canonicalG_coordinate (j : Fin n) (k y : Word n)
    (b : Bool) (i : D) (ψ : D → ℂ) :
    (signFlaggedExtract ρ hAdj hCentral).mulVec
        ((representedCoordinateAxes ρ hAdj hCentral j).canonicalG.mulVec ψ) (k, b, y, i) =
      canonicalGEntry b (y j) * (signFlaggedExtract ρ hAdj hCentral).mulVec ψ (k, b, y + Pi.single j 1, i) := by
  let e : Word n := Pi.single j 1
  let V := signFlaggedExtract ρ hAdj hCentral
  let A := representedCoordinateAxes ρ hAdj hCentral j
  have hx : A.x = ρ (xWord (bitsOfZMod e)) := by rw [bits_single_eq_mask]; rfl
  have hz : A.z = ρ (zWord (bitsOfZMod e)) := by rw [bits_single_eq_mask]; rfl
  have hp : A.phase = ρ (central n 1) := rfl
  have hy : V.mulVec (A.y.mulVec ψ) (k, b, y, i) =
      branchPhase b * (sign (y j + 1) * V.mulVec ψ (k, b, y + e, i)) := by
    rw [ExactCoordinateAxes.y, hx, hz, hp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hY : (e ⬝ᵥ (y + e)) = y j + 1 := by
      simp [e, single_dotProduct]
    change (signFlaggedExtract ρ hAdj hCentral).mulVec
      ((ρ (central n 1)).mulVec ((ρ (xWord (bitsOfZMod e))).mulVec ((ρ (zWord (bitsOfZMod e))).mulVec ψ)))
      (k, b, y, i) = _
    rw [signFlaggedExtract_central, signFlaggedExtract_X, signFlaggedExtract_Z, hY]
  change V.mulVec (A.canonicalG.mulVec ψ) (k, b, y, i) =
    canonicalGEntry b (y j) * V.mulVec ψ (k, b, y + e, i)
  rw [ExactCoordinateAxes.canonicalG, Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    Matrix.add_mulVec, Matrix.mulVec_add, Pi.add_apply, hy, hx]
  have hX := signFlaggedExtract_X ρ hAdj hCentral e k y b i ψ
  change V.mulVec ((ρ (xWord (bitsOfZMod e))).mulVec ψ) (k, b, y, i) = _ at hX
  rw [hX]
  unfold canonicalGEntry
  ring

private def restrictMask (l : List (Fin n)) (a : Word n) : Word n :=
  fun i => if i ∈ l then a i else 0

private noncomputable def canonicalGCoefficientOn (l : List (Fin n)) (a y : Word n) (b : Bool) : ℂ :=
  (l.map (fun j => if a j = 1 then canonicalGEntry b (y j) else 1)).prod

private noncomputable def canonicalGOperatorOn (l : List (Fin n)) (a : Word n) : Matrix D D ℂ :=
  (l.map (fun j => if a j = 1 then (representedCoordinateAxes ρ hAdj hCentral j).canonicalG else 1)).prod

private theorem canonicalGCoefficientOn_shift (l : List (Fin n)) (a y : Word n) (b : Bool)
    (j : Fin n) (h : j ∉ l) :
    canonicalGCoefficientOn l a (y + Pi.single j 1) b = canonicalGCoefficientOn l a y b := by
  unfold canonicalGCoefficientOn
  apply congrArg List.prod
  apply List.map_congr_left
  intro t ht
  have htj : t ≠ j := fun hEq => h (hEq ▸ ht)
  simp [Pi.add_apply, Pi.single_eq_of_ne htj]

private theorem restrictMask_cons_zero (l : List (Fin n)) (j : Fin n) (a : Word n) (h : a j = 0) :
    restrictMask (j :: l) a = restrictMask l a := by
  funext t
  by_cases ht : t = j
  · subst t
    simp [restrictMask, h]
  · simp [restrictMask, ht]

private theorem restrictMask_cons_one (l : List (Fin n)) (j : Fin n) (a : Word n) (h : a j = 1)
    (hNot : j ∉ l) :
    restrictMask (j :: l) a = Pi.single j 1 + restrictMask l a := by
  funext t
  by_cases ht : t = j
  · subst t
    simp [restrictMask, h, hNot, Pi.add_apply]
  · simp [restrictMask, ht, Pi.add_apply]

private theorem signFlaggedExtract_canonicalG_product (l : List (Fin n)) (hNodup : l.Nodup)
    (a k y : Word n) (b : Bool) (i : D) (ψ : D → ℂ) :
    (signFlaggedExtract ρ hAdj hCentral).mulVec ((canonicalGOperatorOn ρ hAdj hCentral l a).mulVec ψ) (k, b, y, i) =
      canonicalGCoefficientOn l a y b *
        (signFlaggedExtract ρ hAdj hCentral).mulVec ψ (k, b, y + restrictMask l a, i) := by
  induction l generalizing y with
  | nil =>
    have hZero : restrictMask ([] : List (Fin n)) a = 0 := by funext t; rfl
    simp only [canonicalGOperatorOn, canonicalGCoefficientOn, List.map_nil, List.prod_nil,
      Matrix.one_mulVec, hZero, add_zero, one_mul]
  | cons j l ih =>
    obtain ⟨hNot, hTail⟩ := List.nodup_cons.mp hNodup
    have ht (z : ZMod 2) : z = 0 ∨ z = 1 := by decide +revert
    rcases ht (a j) with h₀ | h₁
    · have hMat : canonicalGOperatorOn ρ hAdj hCentral (j :: l) a = canonicalGOperatorOn ρ hAdj hCentral l a := by
        simp [canonicalGOperatorOn, h₀]
      have hCoef : canonicalGCoefficientOn (j :: l) a y b = canonicalGCoefficientOn l a y b := by
        simp [canonicalGCoefficientOn, h₀]
      rw [hMat, hCoef, restrictMask_cons_zero l j a h₀, ih hTail]
    · have hMat : canonicalGOperatorOn ρ hAdj hCentral (j :: l) a =
          (representedCoordinateAxes ρ hAdj hCentral j).canonicalG * canonicalGOperatorOn ρ hAdj hCentral l a := by
        simp [canonicalGOperatorOn, h₁]
      have hCoef : canonicalGCoefficientOn (j :: l) a y b =
          canonicalGEntry b (y j) * canonicalGCoefficientOn l a y b := by
        simp [canonicalGCoefficientOn, h₁]
      rw [hMat, hCoef, ← Matrix.mulVec_mulVec, signFlaggedExtract_canonicalG_coordinate,
        ih hTail, canonicalGCoefficientOn_shift l a y b j hNot, restrictMask_cons_one l j a h₁ hNot, add_assoc, mul_assoc]

/-- Product of the canonical one-coordinate G amplitudes on the selected
coordinates. The bitstring argument labels the output row. -/
noncomputable def canonicalGCoefficient (a y : Word n) (b : Bool) : ℂ :=
  canonicalGCoefficientOn (List.finRange n) a y b

theorem canonicalGCoefficient_eq_prod (a y : Word n) (b : Bool) :
    canonicalGCoefficient a y b = ∏ j, if a j = 1 then canonicalGEntry b (y j) else 1 := by
  simp only [canonicalGCoefficient, canonicalGCoefficientOn, List.finRange, List.map_ofFn, List.prod_ofFn,
    Function.comp_apply]

noncomputable def canonicalFCoefficient (a y : Word n) (b : Bool) : ℂ :=
  (branchPhase b ^ hammingWeight (bitsOfZMod a)) *
    (canonicalGCoefficient a y b * sign (a ⬝ᵥ (y + a)))

theorem signFlaggedExtract_canonicalG (a k y : Word n) (b : Bool) (i : D) (ψ : D → ℂ) :
    (signFlaggedExtract ρ hAdj hCentral).mulVec ((canonicalGWord ρ hAdj hCentral (bitsOfZMod a)).mulVec ψ) (k, b, y, i) =
      canonicalGCoefficient a y b * (signFlaggedExtract ρ hAdj hCentral).mulVec ψ (k, b, y + a, i) := by
  let l := List.finRange n
  have hMask : restrictMask l a = a := by funext j; simp [restrictMask, l]
  have hOperator : canonicalGOperatorOn ρ hAdj hCentral l a = canonicalGWord ρ hAdj hCentral (bitsOfZMod a) := by
    let C := fun j => (representedCoordinateAxes ρ hAdj hCentral j).canonicalG
    change (l.map (fun j => if a j = 1 then C j else 1)).prod =
      (l.map (fun j => if bitsOfZMod a j then C j else 1)).prod
    apply congrArg List.prod
    congr 1
    funext j
    simp [bitsOfZMod]
  have h := signFlaggedExtract_canonicalG_product ρ hAdj hCentral l (List.nodup_finRange n) a k y b i ψ
  rw [hMask, hOperator] at h
  exact h

theorem signFlaggedExtract_canonicalF (a k y : Word n) (b : Bool) (i : D) (ψ : D → ℂ) :
    (signFlaggedExtract ρ hAdj hCentral).mulVec ((canonicalFWord ρ hAdj hCentral (bitsOfZMod a)).mulVec ψ) (k, b, y, i) =
      canonicalFCoefficient a y b * (signFlaggedExtract ρ hAdj hCentral).mulVec ψ (k, b, y + a, i) := by
  rw [canonicalFWord, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, signFlaggedExtract_central_pow,
    signFlaggedExtract_canonicalG, signFlaggedExtract_Z, canonicalFCoefficient]
  ring

/-- Each mask of the represented G axis acts on the data word by its
canonical entries, with the separate sign character fixed on the sector. -/
theorem signFlaggedExtract_G (a k y : Word n) (b : Bool) (i : D) (ψ : D → ℂ) :
    (signFlaggedExtract ρ hAdj hCentral).mulVec ((ρ (gWord (bitsOfZMod a))).mulVec ψ) (k, b, y, i) =
      sign (a ⬝ᵥ k) * canonicalGCoefficient a y b *
        (signFlaggedExtract ρ hAdj hCentral).mulVec ψ (k, b, y + a, i) := by
  rw [signFlaggedExtract_G_sign, signFlaggedExtract_canonicalG, mul_assoc]

/-- The derived F axis has the same sign character as G. -/
theorem signFlaggedExtract_F (a k y : Word n) (b : Bool) (i : D) (ψ : D → ℂ) :
    (signFlaggedExtract ρ hAdj hCentral).mulVec
      ((ρ (central n (hammingWeight (bitsOfZMod a)) * gWord (bitsOfZMod a) * zWord (bitsOfZMod a))).mulVec ψ)
      (k, b, y, i) =
      sign (a ⬝ᵥ k) * canonicalFCoefficient a y b *
        (signFlaggedExtract ρ hAdj hCentral).mulVec ψ (k, b, y + a, i) := by
  rw [signFlaggedExtract_F_sign, signFlaggedExtract_canonicalF, mul_assoc]

end QSampVerif.ExtendedPauli
