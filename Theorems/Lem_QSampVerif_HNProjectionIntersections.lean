import Theorems.Lem_QSampVerif_HNMeasuredProjectorTransfer

set_option autoImplicit false

namespace QSampVerif.HNTest

open scoped Matrix

section

variable {I J : Type*} [Fintype I] [DecidableEq I]

noncomputable def projectorProduct (P : J → Matrix I I ℂ) : List J → Matrix I I ℂ
  | [] => 1
  | j :: js => P j * projectorProduct P js

private theorem projection_complement {P : Matrix I I ℂ} (hP : Pᴴ = P) (hP₂ : P * P = P) :
    (1 - P)ᴴ = 1 - P ∧ (1 - P) * (1 - P) = 1 - P := by
  constructor
  · simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP]
  · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP₂, sub_self, sub_zero]

theorem bornWeight_projection_le (P : Matrix I I ℂ) (hP : Pᴴ = P) (hP₂ : P * P = P) (x : I → ℂ) :
    bornWeight (P *ᵥ x) ≤ bornWeight x := by
  obtain ⟨hQ, hQ₂⟩ := projection_complement hP hP₂
  have h := bornWeight_control_projection_split (1 - P) P hQ hP hQ₂ hP₂ (sub_add_cancel 1 P) x
  have hNonneg : 0 ≤ bornWeight ((1 - P) *ᵥ x) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [h, hNonneg]

/-- Rejection by a sequence of projectors is bounded by the sum of its
individual rejection masses on the original vector. -/
theorem projectorProduct_missing_le (P : J → Matrix I I ℂ) (hAdj : ∀ i, (P i)ᴴ = P i) (hSq : ∀ i, P i * P i = P i)
    (js : List J) (x : I → ℂ) :
    bornWeight ((1 - projectorProduct P js) *ᵥ x) ≤ (js.map fun i => bornWeight ((1 - P i) *ᵥ x)).sum := by
  induction js with
  | nil => simp [projectorProduct, bornWeight]
  | cons j js ih =>
    let M := P j
    let T := projectorProduct P js
    have hEq : 1 - M * T = (1 - M) + M * (1 - T) := by simp only [Matrix.mul_sub, Matrix.mul_one]; abel
    obtain ⟨hQ, hQ₂⟩ := projection_complement (hAdj j) (hSq j)
    have hMix := bornWeight_control_projection_mix (1 - M) M hQ (hAdj j) hQ₂ (hSq j) (sub_add_cancel 1 M) x
      ((1 - T) *ᵥ x)
    change bornWeight ((1 - M * T) *ᵥ x) ≤ bornWeight ((1 - M) *ᵥ x) + _
    rw [hEq, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hMix]
    exact add_le_add le_rfl ((bornWeight_projection_le M (hAdj j) (hSq j) ((1 - T) *ᵥ x)).trans ih)

theorem projectorProduct_fin_missing_le_rect {A : Type*} [Fintype A] {m : ℕ}
    (P : J → Matrix I I ℂ) (hAdj : ∀ i, (P i)ᴴ = P i) (hSq : ∀ i, P i * P i = P i)
    (index : Fin m → J) (V : Matrix I A ℂ) (x : A → ℂ) :
    bornWeight (((1 - projectorProduct P (List.ofFn index)) *ₘ V) *ᵥ x) ≤
      ∑ k, bornWeight (((1 - P (index k)) *ₘ V) *ᵥ x) := by
  have h := projectorProduct_missing_le P hAdj hSq (List.ofFn index) (V *ᵥ x)
  rw [List.map_ofFn, List.sum_ofFn] at h
  have hVec (M : Matrix I I ℂ) : (M *ₘ V) *ᵥ x = M *ᵥ (V *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
  simp only [hVec]
  exact h

private theorem projectorProduct_commutes (P : J → Matrix I I ℂ) (js : List J) (U : Matrix I I ℂ)
    (h : ∀ i, U * P i = P i * U) : U * projectorProduct P js = projectorProduct P js * U := by
  induction js with
  | nil => simp [projectorProduct]
  | cons i js ih =>
    calc
      U * projectorProduct P (i :: js) = (U * P i) * projectorProduct P js := by simp [projectorProduct, Matrix.mul_assoc]
      _ = P i * (U * projectorProduct P js) := by rw [h i, Matrix.mul_assoc]
      _ = projectorProduct P (i :: js) * U := by rw [ih]; simp [projectorProduct, Matrix.mul_assoc]

/-- Commuting spectral projectors have an exact joint projector. -/
theorem projectorProduct_projector (P : J → Matrix I I ℂ) (hAdj : ∀ i, (P i)ᴴ = P i) (hSq : ∀ i, P i * P i = P i)
    (hComm : ∀ i j, P i * P j = P j * P i) (js : List J) :
    (projectorProduct P js)ᴴ = projectorProduct P js ∧ projectorProduct P js * projectorProduct P js = projectorProduct P js := by
  induction js with
  | nil => simp [projectorProduct]
  | cons i js ih =>
    have hMove := projectorProduct_commutes P js (P i) (hComm i)
    change (P i * projectorProduct P js)ᴴ = P i * projectorProduct P js ∧
      (P i * projectorProduct P js) * (P i * projectorProduct P js) = P i * projectorProduct P js
    constructor
    · rw [Matrix.conjTranspose_mul, hAdj, ih.1, hMove]
    · calc
        (P i * projectorProduct P js) * (P i * projectorProduct P js) =
            P i * (projectorProduct P js * P i) * projectorProduct P js := by simp only [Matrix.mul_assoc]
        _ = (P i * P i) * (projectorProduct P js * projectorProduct P js) := by rw [← hMove]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hSq, ih.2]

theorem controlProjection_projector (T : Matrix I I ℂ) (hAdj : Tᴴ = T) (hSq : T * T = 1) (b : Bool) :
    (controlProjection T b)ᴴ = controlProjection T b ∧ controlProjection T b * controlProjection T b = controlProjection T b := by
  have h₀ : controlProjection T false = (1 / 2 : ℂ) • (1 + T) := by simp [controlProjection, answerSign]
  have h₁ : controlProjection T true = (1 / 2 : ℂ) • (1 - T) := by simp [controlProjection, answerSign, sub_eq_add_neg]
  have h := conjugation_control_half_projections T hAdj hSq
  dsimp only at h
  rw [← h₀, ← h₁] at h
  cases b
  · exact ⟨h.1, h.2.2.1⟩
  · exact ⟨h.2.1, h.2.2.2.1⟩

theorem controlProjection_commutes (T U : Matrix I I ℂ) (h : T * U = U * T) (a b : Bool) :
    controlProjection T a * controlProjection U b = controlProjection U b * controlProjection T a := by
  simp only [controlProjection, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, h]
  module

end

end QSampVerif.HNTest
