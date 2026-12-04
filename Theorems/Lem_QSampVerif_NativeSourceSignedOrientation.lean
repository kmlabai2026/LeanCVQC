import Theorems.Lem_QSampVerif_NativeSourceFixedTagHistory

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Kronecker Classical

/-- Apply the two original physical operators at the same raw outcome
to the two sides of a signed source density. The outcome is summed once. -/
noncomputable def nativeSourceCrossLinear {A B I : Type*} [Fintype A] [Fintype I]
    (left right : I → Matrix B A ℂ) : Matrix A A ℂ →ₗ[ℝ] Matrix B B ℂ where
  toFun ρ := ∑ i, left i * ρ * (right i)ᴴ
  map_add' ρ σ := by simp only [Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' c ρ := by simp only [Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum,RingHom.id_apply]

theorem nativeSourceCrossLinear_apply {A B I : Type*} [Fintype A] [Fintype I]
    (left right : I → Matrix B A ℂ) (ρ : Matrix A A ℂ) :
    nativeSourceCrossLinear left right ρ = ∑ i, left i * ρ * (right i)ᴴ := rfl

theorem nativeSourceCrossLinear_same {A B I : Type*} [Fintype A] [Fintype I]
    (op : I → Matrix B A ℂ) (ρ : Matrix A A ℂ) :
    nativeSourceCrossLinear op op ρ = krausApply op ρ := rfl

private noncomputable def signedTagBankLinear {A T : Type*} (τ : Matrix T T ℂ) :
    Matrix A A ℂ →ₗ[ℝ] Matrix (A × T) (A × T) ℂ where
  toFun ρ := ρ ⊗ₖ τ
  map_add' ρ σ := Matrix.add_kronecker ρ σ τ
  map_smul' c ρ := Matrix.smul_kronecker c ρ τ

/-- A supplied ideal bank is the same on both sides of the cross term.
Only the one shared copied orientation selects its physical operators. -/
noncomputable def NativeSourceFixedIdealCall.orientedLinear {S : QFHEScheme} {κ L n : ℕ}
    (J : NativeSourceFixedIdealCall S κ L n) (b : Bool) :
    Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℝ] Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ :=
  (nativeSourceCrossLinear (J.supplied b) (J.supplied b)).comp (signedTagBankLinear (J.bank b))

theorem NativeSourceFixedIdealCall.orientedLinear_apply {S : QFHEScheme} {κ L n : ℕ}
    (J : NativeSourceFixedIdealCall S κ L n) (b : Bool) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    J.orientedLinear b ρ = krausApply (J.supplied b) (ρ ⊗ₖ J.bank b) := rfl

private theorem nativeSourceIdealCross_orientation {S : QFHEScheme} {κ L n : ℕ}
    (J : NativeSourceFixedIdealCall S κ L n) :
    nativeSourceCrossLinear J.original J.original = ∑ b : Bool, (1 / 512 : ℝ) • J.orientedLinear b := by
  ext ρ : 1
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,nativeSourceCrossLinear_same,
    NativeSourceFixedIdealCall.orientedLinear_apply]
  rw [← Finset.smul_sum]
  change krausApply J.original ρ = ((1 / 512 : ℝ) : ℂ) • ∑ b, krausApply (J.supplied b) (ρ ⊗ₖ J.bank b)
  norm_num only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  exact J.sum_orientation ρ

/-- The original signed chronology has common native ideal operators
and the two exact rectangular operators at the designated marks. -/
noncomputable def nativeSourceSignedOrientationStep {S : QFHEScheme} {κ L n K : ℕ}
    (J : ∀ i : Fin K, NativeSourceFixedIdealCall S κ L (nativeSourceWidth n i.val))
    (D : Finset (Fin K)) (I : Fin K → Type*) [∀ i, Fintype (I i)]
    (left right : ∀ i : Fin K, I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ)
    (s : Option (Fin K → Bool)) (i : Fin K) :
    Matrix (Qubits (nativeSourceWidth n i.val)) (Qubits (nativeSourceWidth n i.val)) ℂ →ₗ[ℝ]
      Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n (i.val+1))) ℂ :=
  if i ∈ D then nativeSourceCrossLinear (left i) (right i)
  else match s with
  | none => nativeSourceCrossLinear (J i).original (J i).original
  | some copied => (J i).orientedLinear (copied i)

/-- Resolve every pristine original native twirl into one shared
chronological orientation tape for the full signed cross term. At a
designated mark both rectangular operators and their shared raw index
are preserved. The weight is the same as on either positive side. -/
theorem nativeSourceSignedOrientation_chronological {S : QFHEScheme} {κ L n K : ℕ}
    (J : ∀ i : Fin K, NativeSourceFixedIdealCall S κ L (nativeSourceWidth n i.val))
    (D : Finset (Fin K)) (I : Fin K → Type*) [∀ i, Fintype (I i)]
    (left right : ∀ i : Fin K, I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let V (i : ℕ) := Matrix (Qubits (nativeSourceWidth n i)) (Qubits (nativeSourceWidth n i)) ℂ
    dependentChronologicalApply V ρ K (nativeSourceSignedOrientationStep J D I left right none) =
      ∑ s : Fin K → Bool, nativeSourceFixedOrientationWeight D •
        dependentChronologicalApply V ρ K (nativeSourceSignedOrientationStep J D I left right (some s)) := by
  intro V
  let W (i : Fin K) : ℝ := if i ∈ D then 1 / 2 else 1 / 512
  let M (i : Fin K) (b : Bool) := nativeSourceSignedOrientationStep J D I left right (some fun _ => b) i
  have hM (i : Fin K) : nativeSourceSignedOrientationStep J D I left right none i = ∑ b : Bool, W i • M i b := by
    by_cases hi : i ∈ D
    · simp only [nativeSourceSignedOrientationStep,M,W,if_pos hi,Fintype.sum_bool,← add_smul]
      norm_num
    · simpa only [nativeSourceSignedOrientationStep,M,W,if_neg hi] using nativeSourceIdealCross_orientation (J i)
  rw [funext hM,dependentChronologicalApply_independentChoices (V := V) K ρ (fun _ => Bool) (fun i _ => W i) M]
  apply Finset.sum_congr rfl
  intro s _
  rfl

end QSampVerif.HNTest.NativeLabel
