import Theorems.Lem_QSampVerif_NativeSourceFilteredDefect

set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 950000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

private noncomputable def filteredQuestionLinear {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (q : Question 9)
    (records : Finset (SourceRecord S κ L first)) : Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℝ] RetainedDensity n where
  toFun := nativeSourceFilteredQuestion S κ L first next anchor q records
  map_add' ρ τ := by
    simp only [nativeSourceFilteredQuestion, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c ρ := by
    simp only [nativeSourceFilteredQuestion, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, RingHom.id_apply]

private theorem filteredQuestionLinear_apply {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (q : Question 9)
    (records : Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    filteredQuestionLinear S κ L first next anchor q records ρ =
      nativeSourceFilteredQuestion S κ L first next anchor q records ρ := rfl

private noncomputable def sourceAxisMeanLinear {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] [Module ℝ A] [Module ℝ B]
    (F : SourceAxisRequest → A →ₗ[ℝ] B) : A →ₗ[ℝ] B where
  toFun x := sourceAxisMean (fun W => F W x)
  map_add' x y := by simp only [sourceAxisMean,map_add,Finset.sum_add_distrib,smul_add]
  map_smul' c x := by
    simp only [sourceAxisMean,map_smul,← Finset.smul_sum,smul_smul,RingHom.id_apply]
    rw [mul_comm]

private theorem sourceAxisMeanLinear_apply {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module ℝ A] [Module ℝ B] (F : SourceAxisRequest → A →ₗ[ℝ] B) (x : A) :
    sourceAxisMeanLinear F x = sourceAxisMean (fun W => F W x) := rfl

private noncomputable def filteredPairLinear {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (records : Finset (SourceRecord S κ L first)) (pair : Fin 3) :
    Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℝ] RetainedLabelBlocks n where
  toFun ρ := nativeSourceFilteredPair S κ L first next anchor axes decode records ρ pair
  map_add' ρ τ := by
    funext v
    simp only [nativeSourceFilteredPair, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    split <;> simp only [Matrix.mul_add, Matrix.add_mul, add_zero]
  map_smul' c ρ := by
    funext v
    simp only [nativeSourceFilteredPair, Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro r _
    split <;> simp only [Matrix.mul_smul, Matrix.smul_mul, smul_zero]

private theorem filteredPairLinear_apply {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (records : Finset (SourceRecord S κ L first)) (pair : Fin 3) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    filteredPairLinear S κ L first next anchor axes decode records pair ρ =
      nativeSourceFilteredPair S κ L first next anchor axes decode records ρ pair := rfl

/-- A record-selected signed source contribution is linear on the full
incoming operator, including all untouched reference wires. -/
noncomputable def nativeSourceFilteredFamilyMap {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (f : SourceDefectFamily) :
    Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℝ] RetainedLabelBlocks n :=
  match f.1.1 with
  | none =>
    let D := filteredPairLinear S κ L first next anchor axes decode (select (preparationQuestion 9 axes)) f.2
    if f.1.2 then (measureRetainedLabel n axes).comp ((forgetRetainedLabel n).comp D) else D
  | some i =>
    let forced := sourceAxisMeanLinear (fun W => (forgetRetainedLabel n).comp
      (filteredPairLinear S κ L first next anchor (forcedSourceAxes i W) decode (select (forcedSourceQuestion i W)) f.2))
    (defectOuterMap n axes i f.1.2).comp forced

theorem nativeSourceFilteredFamilyMap_apply {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (f : SourceDefectFamily)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    nativeSourceFilteredFamilyMap S κ L first next anchor axes decode select f ρ =
      nativeSourceFilteredFamily S κ L first next anchor axes decode select ρ f := by
  rcases f with ⟨⟨i,b⟩,j⟩
  cases i with
  | none =>
    cases b <;> simp only [nativeSourceFilteredFamilyMap,nativeSourceFilteredFamily,Bool.false_eq_true,if_false,if_true,
      LinearMap.comp_apply,filteredPairLinear_apply]
  | some i =>
    simp only [nativeSourceFilteredFamilyMap,nativeSourceFilteredFamily,sourceAxisMeanLinear_apply,LinearMap.comp_apply,
      filteredPairLinear_apply]

/-- The source's outcome-forgotten hiding residual remains linear after
fixing the original packet and raw reply. -/
noncomputable def nativeSourceFilteredResidualMap {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9)
    (select : Question 9 → Finset (SourceRecord S κ L first)) :
    Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℝ] RetainedLabelBlocks n :=
  let state (q : Question 9) := filteredQuestionLinear S κ L first next anchor q (select q)
  let alternate (i : Fin 19) := sourceAxisMeanLinear (fun W => state (forcedSourceQuestion i W))
  let T (i : Fin 19) := sourceTwirlTerm (nativeTwirlGenerator n) i.val
  (measureRetainedLabel n axes).comp
    ((state (preparationQuestion 9 axes) - state reference) +
      ∑ i, (T i).comp (state reference - alternate i))

theorem nativeSourceFilteredResidualMap_apply {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let request := preparationQuestion 9 axes
    let state (q : Question 9) := nativeSourceFilteredQuestion S κ L first next anchor q (select q) ρ
    let alternate (i : Fin 19) := sourceAxisMean (fun W => state (forcedSourceQuestion i W))
    let T (i : Fin 19) := sourceTwirlTerm (nativeTwirlGenerator n) i.val
    nativeSourceFilteredResidualMap S κ L first next anchor axes reference select ρ =
      measureRetainedLabel n axes ((state request - state reference) + ∑ i, T i (state reference - alternate i)) := by
  dsimp only [nativeSourceFilteredResidualMap]
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.sum_apply,sourceAxisMeanLinear_apply,filteredQuestionLinear_apply]

end QSampVerif.HNTest.NativeLabel
