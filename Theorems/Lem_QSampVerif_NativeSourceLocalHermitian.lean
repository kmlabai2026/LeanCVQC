import Theorems.Lem_QSampVerif_NativeSourceLocalPolarization

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

theorem source_sum_isHermitian {I X : Type*} (s : Finset I) (A : I → Matrix X X ℂ)
    (h : ∀ i ∈ s, (A i).IsHermitian) : (∑ i ∈ s, A i).IsHermitian := by
  change (∑ i ∈ s, A i)ᴴ = _
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl (fun i hi => (h i hi).eq)

private theorem nativeWordChannel_isHermitian {n : ℕ} (c : Layered n)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) (hρ : ρ.IsHermitian) :
    (nativeWordChannel c ρ).IsHermitian :=
  Matrix.isHermitian_mul_mul_conjTranspose _ hρ

private theorem measureRetainedLabel_isHermitian {n : ℕ} (axes : SourceAxisRequest)
    (ρ : RetainedDensity n) (hρ : ρ.IsHermitian) (v : Qubits 9) :
    (measureRetainedLabel n axes ρ v).IsHermitian := by
  have hReconstructed : (classicalReconstruction axes ρ).IsHermitian := by
    unfold classicalReconstruction
    rw [← reportPhaseWord_average]
    refine (source_sum_isHermitian _ _ fun r _ => ?_).smul (rfl : IsSelfAdjoint ((1 / 2 : ℝ)^9))
    exact nativeWordChannel_isHermitian _ _ (nativeWordChannel_isHermitian _ _ hρ)
  exact retainedAnswerBlock_isHermitian v _ hReconstructed

private theorem forgetRetainedLabel_isHermitian {n : ℕ} (x : RetainedLabelBlocks n)
    (hx : ∀ v, (x v).IsHermitian) : (forgetRetainedLabel n x).IsHermitian :=
  (source_sum_isHermitian _ _ (fun v _ => hx v)).submatrix _

private theorem sourceAxisMean_isHermitian {X : Type*} (A : SourceAxisRequest → Matrix X X ℂ)
    (hA : ∀ axes, (A axes).IsHermitian) : (sourceAxisMean A).IsHermitian :=
  (source_sum_isHermitian _ _ (fun W _ => hA W)).smul (rfl : IsSelfAdjoint ((Fintype.card SourceAxisRequest : ℝ)⁻¹))

private theorem nativeFilteredPolarizedPair_isHermitian {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (records : Finset (SourceRecord S κ L first)) (pair : Fin 3) (z : Fin 4)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) (hρ : ρ.IsHermitian) (v : Qubits 9) :
    (nativeFilteredPolarizedPair S κ L first next anchor axes decode records pair z ρ v).IsHermitian := by
  unfold nativeFilteredPolarizedPair
  refine source_sum_isHermitian _ _ (fun r _ => ?_)
  split
  · exact Matrix.isHermitian_mul_mul_conjTranspose _ hρ
  · simp only [Matrix.IsHermitian, Matrix.conjTranspose_zero]

/-- Each physical phase keeps the retained operator Hermitian, including
the effect of the original record filter and all auxiliary twirl coins. -/
theorem nativeSourceFilteredPolarizedFamily_isHermitian {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (hρ : ρ.IsHermitian) (f : SourceDefectFamily) (z : Fin 4) (v : Qubits 9) :
    (nativeSourceFilteredPolarizedFamily S κ L first next anchor axes decode select ρ f z v).IsHermitian := by
  rcases f with ⟨⟨i,b⟩,pair⟩
  let D (a : SourceAxisRequest) (q : Question 9) :=
    nativeFilteredPolarizedPair S κ L first next anchor a decode (select q) pair z ρ
  have hD (a : SourceAxisRequest) (q : Question 9) (u : Qubits 9) : (D a q u).IsHermitian :=
    nativeFilteredPolarizedPair_isHermitian S κ L first next anchor a decode (select q) pair z ρ hρ u
  cases i with
  | none =>
    cases b
    · exact hD axes (preparationQuestion 9 axes) v
    · exact measureRetainedLabel_isHermitian axes _ (forgetRetainedLabel_isHermitian _ (hD _ _)) v
  | some i =>
    let σ := sourceAxisMean (fun W => forgetRetainedLabel n (D (forcedSourceAxes i W) (forcedSourceQuestion i W)))
    have hσ : σ.IsHermitian := sourceAxisMean_isHermitian _ (fun W => forgetRetainedLabel_isHermitian _ (hD _ _))
    change (defectOuterMap n axes i b σ v).IsHermitian
    simp only [defectOuterMap, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply]
    exact measureRetainedLabel_isHermitian axes _
      ((source_sum_isHermitian _ _ (fun r _ => nativeWordChannel_isHermitian _ _ hσ)).smul
        (rfl : IsSelfAdjoint ((1 / 2 : ℝ)^i.val))) v

private theorem nativeTwirlPrefix_isHermitian {n : ℕ} (k : ℕ) (ρ : RetainedDensity n) (hρ : ρ.IsHermitian) :
    (sourceTwirlPrefix (nativeTwirlGenerator n) k ρ).IsHermitian := by
  induction k generalizing ρ with
  | zero => exact hρ
  | succ k ih =>
    simp only [sourceTwirlPrefix, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply]
    exact ih _ ((hρ.add (nativeWordChannel_isHermitian _ _ hρ)).smul (rfl : IsSelfAdjoint (1 / 2 : ℝ)))

/-- The selected outcome-forgotten comparison is Hermitian on every
Hermitian incoming operator, with the original packet and reply selected. -/
theorem nativeSourceFilteredResidualMap_isHermitian {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (reference : Question 9)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (hρ : ρ.IsHermitian) (v : Qubits 9) :
    (nativeSourceFilteredResidualMap S κ L first next anchor axes reference select ρ v).IsHermitian := by
  rw [nativeSourceFilteredResidualMap_apply]
  let state (q : Question 9) := nativeSourceFilteredQuestion S κ L first next anchor q (select q) ρ
  have hState (q : Question 9) : (state q).IsHermitian :=
    source_sum_isHermitian _ _ (fun r _ => Matrix.isHermitian_mul_mul_conjTranspose _ hρ)
  apply measureRetainedLabel_isHermitian
  refine ((hState (preparationQuestion 9 axes)).sub (hState reference)).add (source_sum_isHermitian _ _ ?_)
  intro i _
  have hX := (hState reference).sub (sourceAxisMean_isHermitian _ (fun W => hState (forcedSourceQuestion i W)))
  simp only [sourceTwirlTerm, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply]
  exact ((nativeTwirlPrefix_isHermitian _ _ hX).sub
    (nativeTwirlPrefix_isHermitian _ _ (nativeWordChannel_isHermitian _ _ hX))).smul (rfl : IsSelfAdjoint (1 / 2 : ℝ))

end QSampVerif.HNTest.NativeLabel
