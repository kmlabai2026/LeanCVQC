import Theorems.Lem_QSampVerif_HNNativeSourceDecomposition
import Theorems.Lem_QSampVerif_HNNativeSourceEffects

set_option autoImplicit false
set_option maxRecDepth 7500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix Kronecker ComplexOrder

abbrev RetainedBasis (n : ℕ) := Qubits 9 × (Bool × RetainedMemory n)

private theorem gram_eq_one_of_bornWeight {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (K : Matrix B A ℂ) (hK : ∀ ψ : A → ℂ, bornWeight (K *ᵥ ψ) = bornWeight ψ) :
    Kᴴ * K = 1 := by
  let e := (EuclideanSpace.equiv A ℂ).toLinearEquiv
  let f := (EuclideanSpace.equiv B ℂ).toLinearEquiv
  let L := (f.symm.toLinearMap.comp K.toLin').comp e.toLinearMap
  have hNorm (ψ : EuclideanSpace ℂ A) : ‖L ψ‖ = ‖ψ‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact hK ψ.ofLp
  let U : EuclideanSpace ℂ A →ₗᵢ[ℂ] EuclideanSpace ℂ B := ⟨L, hNorm⟩
  ext x y
  have h := U.inner_map_map (WithLp.toLp 2 (Pi.single x (1 : ℂ))) (WithLp.toLp 2 (Pi.single y (1 : ℂ)))
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at h
  change dotProduct (K *ᵥ Pi.single y 1) (star (K *ᵥ Pi.single x 1)) =
    dotProduct (Pi.single y 1) (star (Pi.single x 1)) at h
  have he (a : A) : K *ᵥ Pi.single a 1 = fun z => K z a := by
    funext z
    simp [Matrix.mulVec_single]
  simp only [he] at h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  change dotProduct (star (fun z => K z x)) (fun z => K z y) = _
  rw [dotProduct_comm, h, dotProduct_comm, dotProduct_single, mul_one]
  by_cases hxy : x = y <;> simp [hxy, Matrix.one_apply, Pi.single, eq_comm]

private theorem krausFamily_of_bornWeight {A B I : Type*}
    [Fintype A] [Fintype B] [Fintype I] [DecidableEq A] (K : I → Matrix B A ℂ)
    (hK : ∀ ψ : A → ℂ, ∑ i, bornWeight (K i *ᵥ ψ) = bornWeight ψ) :
    IsKrausFamily K := by
  let F : Matrix (I × B) A ℂ := Matrix.of fun p a => K p.1 p.2 a
  have hF (ψ : A → ℂ) : bornWeight (F *ᵥ ψ) = bornWeight ψ := by
    unfold bornWeight
    rw [Fintype.sum_prod_type]
    exact hK ψ
  have hh := gram_eq_one_of_bornWeight F hF
  have he : Fᴴ * F = ∑ i, (K i)ᴴ * K i := by
    ext a b
    simp only [F, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.sum_apply,
      Fintype.sum_prod_type]
  exact he.symm.trans hh

/-- The first-response Kraus operator, including the exact physically
implemented extraction and the fixed answer-independent chart. -/
noncomputable def retainedRecordOperator {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (q : Question 9) (r : SourceRecord S κ L first) :
    Matrix (RetainedBasis n) (Qubits n) ℂ :=
  (retainedLayoutState n).toMatrix' *
    sourceSignedDilation B anchor *
    compiledFirstOperator S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9)) r

theorem retainedRecordOperator_mulVec {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (q : Question 9) (r : SourceRecord S κ L first) (ψ : QState n) :
    retainedRecordOperator S κ L first B anchor q r *ᵥ ψ =
      retainedLayoutState n (sourceSignedDilation B anchor *ᵥ
        compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9)) ψ r) := by
  simp only [retainedRecordOperator, ← Matrix.mulVec_mulVec, compiledFirstOperator_mulVec]
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']

theorem retainedRecordOperator_krausFamily {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (q : Question 9) :
    IsKrausFamily (retainedRecordOperator S κ L first B anchor q) := by
  apply krausFamily_of_bornWeight
  intro ψ
  simp only [retainedRecordOperator_mulVec, retainedLayoutState_bornWeight,
    bornWeight_isometry _ (sourceSignedDilation_isometry B anchor)]
  exact compiledCHSHFirstState_sum S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9)) ψ

/-- The real source's answer-specific Kraus operator preserves the actual
branch weight of the corresponding encrypted first-response record. -/
noncomputable def nativeRealBranchOperator {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (v : Qubits 9) (r : SourceRecord S κ L first) : Matrix (RetainedBasis n) (Qubits n) ℂ :=
  if v = preparationBits (oldSourceLabel S κ L first axes decode r) then
    retainedRecordOperator S κ L first B anchor (preparationQuestion 9 axes) r else 0

noncomputable def nativeRealSourceBranch {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (v : Qubits 9) : Superop (Qubits n) (RetainedBasis n) :=
  krausApply (nativeRealBranchOperator S κ L first B anchor axes decode v)

theorem nativeRealBranchOperator_krausFamily {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder) :
    IsKrausFamily (fun p : Qubits 9 × SourceRecord S κ L first =>
      nativeRealBranchOperator S κ L first B anchor axes decode p.1 p.2) := by
  unfold IsKrausFamily
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  let K := retainedRecordOperator S κ L first B anchor (preparationQuestion 9 axes)
  have hTerm (r : SourceRecord S κ L first) :
      (∑ v : Qubits 9, (nativeRealBranchOperator S κ L first B anchor axes decode v r)ᴴ *
        nativeRealBranchOperator S κ L first B anchor axes decode v r) = (K r)ᴴ * K r := by
    let label := preparationBits (oldSourceLabel S κ L first axes decode r)
    rw [Finset.sum_eq_single label]
    · simp [nativeRealBranchOperator, label, K]
    · intro v _ hv
      simp [nativeRealBranchOperator, label, hv]
    · simp
  simp only [hTerm]
  exact retainedRecordOperator_krausFamily S κ L first B anchor _

/-- The branch operators of Section 13 reproduce the physical real source
on every pure input, with the original outcome probability already included. -/
theorem nativeRealSourceBranch_actual {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (v : Qubits 9) :
    let ψ := runLayered prep (zeroState n)
    nativeRealSourceBranch S κ L first B anchor axes decode v (Matrix.vecMulVec ψ (star ψ)) =
      nativeLabelledSource S κ L first B prep anchor axes decode false v := by
  dsimp only
  simp only [nativeRealSourceBranch, krausApply, nativeLabelledSource]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : v = preparationBits (oldSourceLabel S κ L first axes decode r)
  · rw [nativeRealBranchOperator, if_pos h, if_pos h, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      ← Matrix.star_mulVec, retainedRecordOperator_mulVec]
    ext x y
    rfl
  · rw [nativeRealBranchOperator, if_neg h, if_neg h]
    simp

/-- The trace of the normalized complete preparation instrument is exactly
the input trace, before any postselection. -/
theorem nativeRealSourceBranch_sum_trace {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    (∑ v : Qubits 9, (nativeRealSourceBranch S κ L first B anchor axes decode v ρ).trace) = ρ.trace := by
  have hK := nativeRealBranchOperator_krausFamily S κ L first B anchor axes decode
  unfold IsKrausFamily at hK
  let K (v : Qubits 9) (r : SourceRecord S κ L first) := nativeRealBranchOperator S κ L first B anchor axes decode v r
  simp only [nativeRealSourceBranch, krausApply, Matrix.trace_sum]
  change (∑ v : Qubits 9, ∑ r : SourceRecord S κ L first, (K v r * ρ * (K v r)ᴴ).trace) = ρ.trace
  have hOne (v : Qubits 9) (r : SourceRecord S κ L first) :
      (K v r * ρ * (K v r)ᴴ).trace = (((K v r)ᴴ * K v r) * ρ).trace := by
    rw [Matrix.trace_mul_comm (K v r * ρ), ← Matrix.mul_assoc]
  simp only [hOne, ← Matrix.trace_sum, ← Matrix.sum_mul]
  rw [Fintype.sum_prod_type] at hK
  change (∑ v : Qubits 9, ∑ r : SourceRecord S κ L first, (K v r)ᴴ * K v r) = 1 at hK
  rw [hK, Matrix.one_mul]

theorem nativeRealSourceBranch_positive {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) (hρ : ρ.PosSemidef) (v : Qubits 9) :
    (nativeRealSourceBranch S κ L first B anchor axes decode v ρ).PosSemidef := by
  unfold nativeRealSourceBranch krausApply
  exact Matrix.posSemidef_sum _ fun r _ => hρ.mul_mul_conjTranspose_same _

/-- The actual collection of unnormalized answers can be evaluated by a
uniform nine-bit average and the factor 512 used in the Fourier expansion. -/
theorem nativeRealSource_uniform_answer {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    (∑ v : Qubits 9, (Matrix.single v v (1 : ℂ)) ⊗ₖ
      nativeRealSourceBranch S κ L first B anchor axes decode v ρ) =
    (512 : ℂ) • ((1 / 512 : ℂ) • ∑ v : Qubits 9, (Matrix.single v v (1 : ℂ)) ⊗ₖ
      nativeRealSourceBranch S κ L first B anchor axes decode v ρ) := by
  rw [smul_smul, show (512 : ℂ) * (1 / 512) = 1 by norm_num, one_smul]

end QSampVerif.HNTest.NativeLabel
