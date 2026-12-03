import Theorems.Lem_QSampVerif_HNNativePreparationInstrument
import Theorems.Lem_QSampVerif_HNNativeDefectBranches

set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 80000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

/-- The physical branch accepts the good preparation projection or its
complement while retaining the same decoded answer and first-response record. -/
noncomputable def nativeDefectSideOperator {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (good : Bool) (r : SourceRecord S κ L first) : Matrix (RetainedBasis n) (Qubits n) ℂ :=
  let P := sourceExtractionProjector axes (preparationBits (oldSourceLabel S κ L first axes decode r)) (RetainedMemory n)
  (if good then P else 1 - P) * retainedRecordOperator S κ L first next anchor (preparationQuestion 9 axes) r

private theorem binaryProjectorKrausFamily {A B I : Type*} [Fintype I] [Fintype B]
    [DecidableEq A] [DecidableEq B] (K : I → Matrix B A ℂ) (P : I → Matrix B B ℂ)
    (hK : IsKrausFamily K) (hP : ∀ r, (P r)ᴴ = P r) (hP₂ : ∀ r, P r * P r = P r) :
    IsKrausFamily (fun p : I × Bool => (if p.2 then P p.1 else 1 - P p.1) * K p.1) := by
  unfold IsKrausFamily at hK ⊢
  rw [Fintype.sum_prod_type, ← hK]
  apply Finset.sum_congr rfl
  intro r _
  let D := P r
  have hD : Dᴴ = D := hP r
  have hD₂ : D * D = D := hP₂ r
  have hC : (1 - D) * (1 - D) = 1 - D := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hD₂, sub_self, sub_zero]
  rw [Fintype.sum_bool]
  change (D * K r)ᴴ * (D * K r) + ((1 - D) * K r)ᴴ * ((1 - D) * K r) = (K r)ᴴ * K r
  calc
    _ = (K r)ᴴ * (D * D + (1 - D) * (1 - D)) * K r := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hD,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = _ := by rw [hC, hD₂, add_sub_cancel, Matrix.mul_one]

/-- The two native G/B records resolve the unrestricted first-response Kraus
mass, so reading the marker implements a complete binary instrument. -/
theorem nativeDefectSideOperator_krausFamily {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder) :
    IsKrausFamily (fun p : SourceRecord S κ L first × Bool =>
      nativeDefectSideOperator S κ L first next anchor axes decode p.2 p.1) := by
  let K := retainedRecordOperator S κ L first next anchor (preparationQuestion 9 axes)
  let P (r : SourceRecord S κ L first) :=
    sourceExtractionProjector axes (preparationBits (oldSourceLabel S κ L first axes decode r)) (RetainedMemory n)
  classical
  exact binaryProjectorKrausFamily K P (retainedRecordOperator_krausFamily S κ L first next anchor _)
    (fun r => sourceExtractionProjector_hermitian axes _ _) (fun r => sourceExtractionProjector_idempotent axes _ _)

theorem nativeDefectSideOperator_mulVec {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (good : Bool) (r : SourceRecord S κ L first) :
    nativeDefectSideOperator S κ L first next anchor axes decode good r *ᵥ runLayered prep (zeroState n) =
      fun p => nativeDefectSide S κ L first next prep anchor axes decode good r ((retainedLayoutBasis n).symm p) := by
  let lab := oldSourceLabel S κ L first axes decode r
  let u := sourceSignedRecord S κ L first next prep anchor axes r
  let P := sourceExtractionProjector axes (preparationBits lab) (RetainedMemory n)
  have hMap (t : MinusBasis 9 (Qubits n) → ℂ) :
      (fun p => retainedSignedDataChart n t ((retainedLayoutBasis n).symm p)) = retainedLayoutState n t := rfl
  have hGood : (fun p => retainedSourceRecord S κ L first next prep anchor axes decode true r
      ((retainedLayoutBasis n).symm p)) = P *ᵥ retainedLayoutState n u := by
    simp only [retainedSourceRecord, if_true]
    rw [hMap]
    exact retainedLayoutState_projector axes lab u
  have hReal : (fun p => retainedSourceRecord S κ L first next prep anchor axes decode false r
      ((retainedLayoutBasis n).symm p)) = retainedLayoutState n u := rfl
  rw [nativeDefectSideOperator, ← Matrix.mulVec_mulVec, retainedRecordOperator_mulVec]
  change (if good then P else 1 - P) *ᵥ retainedLayoutState n u = _
  cases good
  · simp only [Bool.false_eq_true, if_false, Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [← hGood, ← hReal]
    rfl
  · rw [if_pos rfl, ← hGood]
    rfl

/-- The fixed-input marker is the actual native circuit, on any incoming
amplitude vector and with the entire adaptive first-response record retained. -/
theorem nativeDefectSideOperator_physical {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (good : Bool) (r : SourceRecord S κ L first) (input : QState n) :
    let lab := oldSourceLabel S κ L first axes decode r
    let q := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
    let u := sourceSignedDilation next anchor *ᵥ compiledCHSHFirstState S κ L (Question.frameWidth 9) first q input r
    let ψ := retainedSignedDataChart n u
    let C := defectCircuit (retainedDefectLayout n (preparationBits lab)) axes
    (fun p => let x := (retainedLayoutBasis n).symm p
      if x (retainedDefectWire n) then 0
      else runLayered C ψ (Function.update x (retainedDefectWire n) good)) =
      nativeDefectSideOperator S κ L first next anchor axes decode good r *ᵥ input := by
  dsimp only
  rw [retainedDefectCircuit_projector]
  · rw [nativeDefectSideOperator, ← Matrix.mulVec_mulVec, retainedRecordOperator_mulVec]
    rfl
  · exact retainedSignedDataChart_clean _

private noncomputable def crossOperatorMap {A B : Type*} [Fintype A] (L R : Matrix B A ℂ) :
    Matrix A A ℂ →ₗ[ℝ] Matrix B B ℂ where
  toFun X := L * X * Rᴴ
  map_add' a b := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c a := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- Each preparation-error pair defines a linear branch on arbitrary
incoming density operators, with its original decoded answer kept. -/
noncomputable def nativeDefectPairOperator {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (pair : Fin 3) : Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℝ] RetainedLabelBlocks n :=
  LinearMap.pi fun v => ∑ r : SourceRecord S κ L first,
    if v = preparationBits (oldSourceLabel S κ L first axes decode r) then
      crossOperatorMap (nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).1 r)
        (nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).2 r)
    else 0

/-- The real preparation filtered on the good native marker while retaining
the old answer and its original unnormalized branch probability. -/
noncomputable def nativeGoodSourceBranch {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (v : Qubits 9) : Superop (Qubits n) (RetainedBasis n) :=
  krausApply fun r : SourceRecord S κ L first =>
    if v = preparationBits (oldSourceLabel S κ L first axes decode r) then
      nativeDefectSideOperator S κ L first next anchor axes decode true r else 0

private theorem cross_real_sub_good {A B : Type*} [Fintype A] (K G D : Matrix B A ℂ)
    (ρ : Matrix A A ℂ) (h : K = G + D) :
    K * ρ * Kᴴ - G * ρ * Gᴴ = G * ρ * Dᴴ + D * ρ * Gᴴ + D * ρ * Dᴴ := by
  rw [h]
  simp only [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
  abel

/-- The actual source difference at the original label is exactly the three
common-record cross terms on every operator, including entangled inputs. -/
theorem nativeDefectPairOperator_sum {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (v : Qubits 9) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    nativeRealSourceBranch S κ L first next anchor axes decode v ρ -
        nativeGoodSourceBranch S κ L first next anchor axes decode v ρ =
      ∑ pair : Fin 3, nativeDefectPairOperator S κ L first next anchor axes decode pair ρ v := by
  simp only [nativeRealSourceBranch, nativeGoodSourceBranch, krausApply, Fin.sum_univ_three,
    nativeDefectPairOperator, LinearMap.pi_apply, LinearMap.sum_apply, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : v = preparationBits (oldSourceLabel S κ L first axes decode r)
  · simp only [nativeRealBranchOperator, if_pos h, crossOperatorMap, LinearMap.coe_mk, AddHom.coe_mk]
    let K := retainedRecordOperator S κ L first next anchor (preparationQuestion 9 axes) r
    let G := nativeDefectSideOperator S κ L first next anchor axes decode true r
    let D := nativeDefectSideOperator S κ L first next anchor axes decode false r
    have hh : K = G + D := by
      simp only [K, G, D, nativeDefectSideOperator, if_true, Bool.false_eq_true, if_false,
        Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
    exact cross_real_sub_good K G D ρ hh
  · simp only [nativeRealBranchOperator, if_neg h, Matrix.zero_mul, sub_self, LinearMap.zero_apply, add_zero]

theorem nativeDefectPairOperator_actual {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (pair : Fin 3) :
    let ψ := runLayered prep (zeroState n)
    nativeDefectPairOperator S κ L first next anchor axes decode pair (Matrix.vecMulVec ψ (star ψ)) =
      nativeLabelledDefectPair S κ L first next prep anchor axes decode pair := by
  dsimp only
  funext v
  simp only [nativeDefectPairOperator, LinearMap.pi_apply, LinearMap.sum_apply, nativeLabelledDefectPair]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : v = preparationBits (oldSourceLabel S κ L first axes decode r)
  · simp only [if_pos h, crossOperatorMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_vecMulVec,
      Matrix.vecMulVec_mul, ← Matrix.star_mulVec, nativeDefectSideOperator_mulVec]
    ext x y
    rfl
  · simp only [if_neg h, LinearMap.zero_apply]

end QSampVerif.HNTest.NativeLabel
