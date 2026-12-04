import Theorems.Lem_QSampVerif_NativeSourceSignedOrientation
import Theorems.Lem_QSampVerif_PhysicalCrossTerms

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Kronecker MatrixOrder ComplexOrder Classical

/-- Two diagonal densities and their signed cross density share one
physical outcome register. -/
def NativeSourcePairedFactors {A : Type} (left right cross : Matrix A A ℂ) : Prop :=
  ∃ T : Type, ∃ hT : Fintype T,
    letI := hT
    ∃ L R : Matrix A T ℂ, left = L*Lᴴ ∧ right = R*Rᴴ ∧ cross = L*Rᴴ

theorem nativeSourcePairedFactors_dyads {A : Type} (u v : A → ℂ) :
    NativeSourcePairedFactors (Matrix.vecMulVec u (star u)) (Matrix.vecMulVec v (star v))
      (Matrix.vecMulVec u (star v)) := by
  refine ⟨Unit,inferInstance,Matrix.of fun a _ => u a, Matrix.of fun a _ => v a, ?_⟩
  constructor
  · ext a b
    simp only [Matrix.vecMulVec_apply,Pi.star_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.of_apply,Fintype.sum_unique]
  · constructor <;> ext a b <;>
      simp only [Matrix.vecMulVec_apply,Pi.star_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
        Matrix.of_apply,Fintype.sum_unique]

private noncomputable def nativeSourceKrausFactors {A B I T : Type} [Fintype A]
    (K : I → Matrix B A ℂ) (F : Matrix A T ℂ) : Matrix B (I × T) ℂ :=
  Matrix.of fun b p => (K p.1 * F) b p.2

private theorem nativeSourceCrossLinear_factors {A B I T : Type} [Fintype A] [Fintype I] [Fintype T]
    (K L : I → Matrix B A ℂ) (F G : Matrix A T ℂ) :
    nativeSourceCrossLinear K L (F * Gᴴ) = nativeSourceKrausFactors K F * (nativeSourceKrausFactors L G)ᴴ := by
  have h (i : I) : K i * (F * Gᴴ) * (L i)ᴴ = (K i * F) * (L i * G)ᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  simp only [nativeSourceCrossLinear_apply,h]
  ext y z
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    nativeSourceKrausFactors, Matrix.of_apply]
  rw [Fintype.sum_prod_type]

theorem NativeSourcePairedFactors.crossLinear {A B I : Type} [Fintype A] [Fintype I]
    {ρ σ ξ : Matrix A A ℂ} (h : NativeSourcePairedFactors ρ σ ξ) (K L : I → Matrix B A ℂ) :
    NativeSourcePairedFactors (nativeSourceCrossLinear K K ρ) (nativeSourceCrossLinear L L σ)
      (nativeSourceCrossLinear K L ξ) := by
  obtain ⟨T,hT,F,G,rfl,rfl,rfl⟩ := h
  let _ : Fintype T := hT
  exact ⟨I × T,inferInstance,nativeSourceKrausFactors K F,nativeSourceKrausFactors L G,
    nativeSourceCrossLinear_factors K K F F,nativeSourceCrossLinear_factors L L G G,nativeSourceCrossLinear_factors K L F G⟩

theorem NativeSourcePairedFactors.kronecker {A B : Type} [Fintype B] [DecidableEq B]
    {ρ σ ξ : Matrix A A ℂ} (h : NativeSourcePairedFactors ρ σ ξ) {τ : Matrix B B ℂ} (hτ : τ.PosSemidef) :
    NativeSourcePairedFactors (ρ ⊗ₖ τ) (σ ⊗ₖ τ) (ξ ⊗ₖ τ) := by
  obtain ⟨T,hT,F,G,rfl,rfl,rfl⟩ := h
  obtain ⟨Z,hZ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hτ.nonneg
  let _ : Fintype T := hT
  have hτ' : τ = Zᴴ * Z := by simpa only [Matrix.star_eq_conjTranspose] using hZ
  rw [hτ']
  refine ⟨T × B,inferInstance,F ⊗ₖ Zᴴ,G ⊗ₖ Zᴴ,?_,?_,?_⟩ <;>
    simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_conjTranspose,← Matrix.mul_kronecker_mul]

private theorem nativeSourceFixedIdealCall_bank_posSemidef {S : QFHEScheme} {κ L n : ℕ}
    (J : NativeSourceFixedIdealCall S κ L n) (b : Bool) : (J.bank b).PosSemidef := by
  cases b
  · simp only [NativeSourceFixedIdealCall.bank,Bool.false_eq_true,if_false]
    exact sourceBankState_posSemidef _ _
  · simp only [NativeSourceFixedIdealCall.bank,if_true,sourceBankState_conj]
    exact sourceBankState_posSemidef _ _

private theorem nativeSourceSignedOrientationStep_factors {S : QFHEScheme} {κ L n K : ℕ}
    (J : ∀ i : Fin K, NativeSourceFixedIdealCall S κ L (nativeSourceWidth n i.val))
    (D : Finset (Fin K)) (I : Fin K → Type) [∀ i, Fintype (I i)]
    (left right : ∀ i : Fin K, I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ)
    (s : Fin K → Bool) (i : Fin K) {ρ σ ξ : Matrix (Qubits (nativeSourceWidth n i.val)) (Qubits (nativeSourceWidth n i.val)) ℂ}
    (h : NativeSourcePairedFactors ρ σ ξ) :
    NativeSourcePairedFactors (nativeSourceSignedOrientationStep J D I left left (some s) i ρ)
      (nativeSourceSignedOrientationStep J D I right right (some s) i σ)
      (nativeSourceSignedOrientationStep J D I left right (some s) i ξ) := by
  by_cases hi : i ∈ D
  · simpa only [nativeSourceSignedOrientationStep,if_pos hi] using h.crossLinear (left i) (right i)
  · simp only [nativeSourceSignedOrientationStep,if_neg hi]
    exact
      (h.kronecker (nativeSourceFixedIdealCall_bank_posSemidef (J i) (s i))).crossLinear ((J i).supplied (s i)) ((J i).supplied (s i))

private theorem nativeSourcePairedFactors_chronological {A : ℕ → Type}
    (N : ℕ) (ρ σ ξ : Matrix (A 0) (A 0) ℂ) (hStart : NativeSourcePairedFactors ρ σ ξ)
    (left right cross : ∀ i : Fin N, Matrix (A i.val) (A i.val) ℂ →ₗ[ℝ] Matrix (A (i.val+1)) (A (i.val+1)) ℂ)
    (hStep : ∀ i ρ σ ξ, NativeSourcePairedFactors ρ σ ξ → NativeSourcePairedFactors (left i ρ) (right i σ) (cross i ξ)) :
    let V (i : ℕ) := Matrix (A i) (A i) ℂ
    NativeSourcePairedFactors (dependentChronologicalApply V ρ N left)
      (dependentChronologicalApply V σ N right) (dependentChronologicalApply V ξ N cross) := by
  intro V
  induction N with
  | zero => exact hStart
  | succ N ih =>
    simp only [dependentChronologicalApply_succ]
    apply hStep
    exact ih _ _ _ (fun i => hStep i.castSucc)

/-- At a fixed copied orientation tape, the two actual marked positive
sides and the physical signed term still have a common outcome chart. -/
theorem nativeSourceSignedOrientation_factors {S : QFHEScheme} {κ L n K : ℕ}
    (J : ∀ i : Fin K, NativeSourceFixedIdealCall S κ L (nativeSourceWidth n i.val))
    (D : Finset (Fin K)) (I : Fin K → Type) [∀ i, Fintype (I i)]
    (left right : ∀ i : Fin K, I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ)
    (s : Fin K → Bool) (ρ σ ξ : Matrix (Qubits n) (Qubits n) ℂ) (hStart : NativeSourcePairedFactors ρ σ ξ) :
    let V (i : ℕ) := Matrix (Qubits (nativeSourceWidth n i)) (Qubits (nativeSourceWidth n i)) ℂ
    NativeSourcePairedFactors (dependentChronologicalApply V ρ K (nativeSourceSignedOrientationStep J D I left left (some s)))
      (dependentChronologicalApply V σ K (nativeSourceSignedOrientationStep J D I right right (some s)))
      (dependentChronologicalApply V ξ K (nativeSourceSignedOrientationStep J D I left right (some s))) :=
  nativeSourcePairedFactors_chronological (A := fun i => Qubits (nativeSourceWidth n i)) K ρ σ ξ hStart
    (nativeSourceSignedOrientationStep J D I left left (some s))
    (nativeSourceSignedOrientationStep J D I right right (some s))
    (nativeSourceSignedOrientationStep J D I left right (some s))
    (fun i _ _ _ => nativeSourceSignedOrientationStep_factors J D I left right s i)

end QSampVerif.HNTest.NativeLabel
