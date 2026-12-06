import Theorems.Lem_QSampVerif_NativeQPIPTensorFusion
import Theorems.Lem_QSampVerif_DistillationLiveReference

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 11500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation
open scoped Matrix Classical

noncomputable section

/-- The weighted average of the literal record readers,
with each secret's original private record type retained. -/
def graphRecordedTensorAverage {Θ I Q O Z : Type*} [Fintype Θ] {R : Θ → I → Type*}
    (w : Θ → ℝ)
    (read : ∀ θ, Matrix (∀ i, R θ i) (∀ i, R θ i) ℂ →ₗ[ℂ] (Matrix (O × Q) (O × Q) ℂ →ₗ[ℂ] (Z → ℂ))) :
    ((θ : Θ) → Matrix (∀ i, R θ i) (∀ i, R θ i) ℂ) →ₗ[ℂ] (Matrix (O × Q) (O × Q) ℂ →ₗ[ℂ] (Z → ℂ)) :=
  ∑ θ, (w θ : ℂ) • (read θ).comp (LinearMap.proj θ)

theorem graphRecordedTensorAverage_apply {Θ I Q O Z : Type*} [Fintype Θ] {R : Θ → I → Type*}
    (w : Θ → ℝ)
    (read : ∀ θ, Matrix (∀ i, R θ i) (∀ i, R θ i) ℂ →ₗ[ℂ] (Matrix (O × Q) (O × Q) ℂ →ₗ[ℂ] (Z → ℂ)))
    (X : ∀ θ, Matrix (∀ i, R θ i) (∀ i, R θ i) ℂ) (Y : Matrix (O × Q) (O × Q) ℂ) :
    graphRecordedTensorAverage w read X Y = ∑ θ, (w θ : ℂ) • read θ (X θ) Y := by
  simp only [graphRecordedTensorAverage,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply]

/-- The normalized original all-live ciphertext reference, after
attaching the fixed spectator. -/
def graphEffectiveCipherMass {Q O : Type*} [Fintype Q] [Fintype O] (G : Matrix O Q ℂ) : ℝ :=
  (Fintype.card Q : ℝ)⁻¹ * bornWeight (ciphertextCoefficients G)

/-- The effective ciphertext has precisely the original normalized
live reference after the fixed spectator is attached. -/
theorem graphEffectiveCipherMass_attach {Q O S : Type*} [Fintype Q] [DecidableEq Q] [Fintype O] [Fintype S]
    (G : Matrix O (Q × S) ℂ) (η : S → ℂ) :
    graphEffectiveCipherMass (G * ciphertextAuxAttach Q η) =
      refMass (liveReference Q (Matrix.vecMulVec η (star η))) G := by
  have h := ciphertextCoefficients_aux_reference G η
  dsimp only at h
  rw [bornWeight_scaleSqrt _ (by positivity)] at h
  simpa only [graphEffectiveCipherMass,liveReference,Complex.ofReal_inv,Complex.ofReal_natCast] using h

private theorem coefficientCol_refMass {Q O : Type*} [Fintype Q] [Fintype O] (G : Matrix O Q ℂ) :
    refMass (1 : Matrix Unit Unit ℂ) (Matrix.replicateCol Unit (ciphertextCoefficients G)) =
      bornWeight (ciphertextCoefficients G) := by
  let u : Unit → ℂ := fun _ => 1
  have hU : Matrix.vecMulVec u (star u) = 1 := by
    ext ⟨⟩ ⟨⟩
    simp [u,Matrix.vecMulVec_apply]
  rw [← hU,refMass_ket]
  simp [u,bornWeight,Matrix.mulVec,dotProduct]

private theorem coefficientCol_cross {Q O : Type*} (G H : Matrix O Q ℂ) :
    Matrix.replicateCol Unit (ciphertextCoefficients G) * (Matrix.replicateCol Unit (ciphertextCoefficients H))ᴴ =
      Matrix.vecMulVec (ciphertextCoefficients G) (star (ciphertextCoefficients H)) := by
  ext a b
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_unique,Matrix.replicateCol_apply,
    Matrix.vecMulVec_apply,Pi.star_apply]

/-- Apply the original source cross-term estimate to the shared raw
ciphertext row and the two bounded private copy products. It suffices
to bound the actual positive polarized rows on the same low event. -/
theorem graphRecordedTensorAverage_cross_le {Θ I Q O Z : Type*} [Fintype Θ] [Fintype I] [Fintype Q] [Fintype O]
    [Fintype Z] [DecidableEq I] {R : Θ → I → Type*} [∀ θ i, Fintype (R θ i)]
    (w : Θ → ℝ)
    (read : ∀ θ, Matrix (∀ i, R θ i) (∀ i, R θ i) ℂ →ₗ[ℂ] (Matrix (O × Q) (O × Q) ℂ →ₗ[ℂ] (Z → ℂ)))
    (S U : Finset I) (d : ℕ) (hS : S.card ≤ d) (hU : U.card ≤ d)
    (a b : ∀ θ : Θ, ∀ i, EuclideanSpace ℂ (R θ i)) (ha : ∀ θ i, ‖a θ i‖ ≤ 1) (hb : ∀ θ i, ‖b θ i‖ ≤ 1)
    (hAgree : ∀ θ i, i ∉ S ∪ U → a θ i = b θ i) (G H : Matrix O Q ℂ) (target : Z → ℂ) (ε : ℝ) (hε : 0 ≤ ε) :
    let T := graphRecordedTensorAverage w read
    (∀ (phase : (S ∪ U : Finset I) → Fin 4) (N : Matrix O Q ℂ),
      let u (θ : Θ) := copywisePolarizedVector (S ∪ U) (a θ) (b θ) phase
      acceptedL1 (centerAccepted target (T (fun θ => copywiseOuterProduct (u θ) (u θ))
        (Matrix.vecMulVec (ciphertextCoefficients N) (star (ciphertextCoefficients N))))) ≤
          2 * ε * graphEffectiveCipherMass N) →
    acceptedL1 (centerAccepted target (T (fun θ => copywiseOuterProduct (a θ) (b θ))
      (Matrix.vecMulVec (ciphertextCoefficients G) (star (ciphertextCoefficients H))))) ≤
        4 * 16 ^ d * ε * Real.sqrt (graphEffectiveCipherMass G * graphEffectiveCipherMass H) := by
  intro T hPositive
  let D : ℝ := (Fintype.card Q : ℝ)⁻¹
  have hD : 0 ≤ D := by positivity
  let F : Matrix Unit Unit ℂ := 1
  let K (N : Matrix O Q ℂ) := Matrix.replicateCol Unit (ciphertextCoefficients N)
  have hF : Fᴴ * F = 1 := by simp [F]
  have hIdentity : Fᴴ * F * F = 1 := by simp [F]
  have hPolar : ∀ (phase : (S ∪ U : Finset I) → Fin 4) (M : Matrix (O × Q) Unit ℂ),
      let u (θ : Θ) := copywisePolarizedVector (S ∪ U) (a θ) (b θ) phase
      acceptedL1 (centerAccepted target (T (fun θ => copywiseOuterProduct (u θ) (u θ)) (M * (Fᴴ * F * F) * Mᴴ))) ≤
        2 * (ε * D) * refMass (Fᴴ * F) M := by
    intro phase M u
    let N : Matrix O Q ℂ := Matrix.of fun o q => M (o,q) ()
    have hM : M = K N := by ext ⟨o,q⟩ ⟨⟩; rfl
    rw [hM,hIdentity,hF,Matrix.mul_one,coefficientCol_cross,coefficientCol_refMass]
    exact (hPositive phase N).trans (le_of_eq (by unfold graphEffectiveCipherMass D; ring))
  have h := acceptedPreparationCross_dependentCopies_le S U d hS hU a b ha hb hAgree F F (K G) (K H) target T
    (ε*D) (mul_nonneg hε hD) hPolar
  rw [hIdentity,hF,Matrix.mul_one,coefficientCol_cross,coefficientCol_refMass,coefficientCol_refMass] at h
  convert h using 1
  have hMass : Real.sqrt (graphEffectiveCipherMass G * graphEffectiveCipherMass H) =
      D * Real.sqrt (bornWeight (ciphertextCoefficients G) * bornWeight (ciphertextCoefficients H)) := by
    change Real.sqrt ((D * _) * (D * _)) = _
    rw [show (D * bornWeight (ciphertextCoefficients G)) * (D * bornWeight (ciphertextCoefficients H)) =
      D^2 * (bornWeight (ciphertextCoefficients G) * bornWeight (ciphertextCoefficients H)) by ring,
      Real.sqrt_mul (sq_nonneg D),Real.sqrt_sq hD]
  rw [hMass]
  ring

end

end QSampVerif
