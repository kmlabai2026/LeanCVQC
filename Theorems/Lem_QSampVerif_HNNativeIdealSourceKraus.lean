import Theorems.Lem_QSampVerif_HNNativeIdealTwirlKraus
import Theorems.Lem_QSampVerif_ProjectedTwirlKraus

set_option autoImplicit false
set_option maxRecDepth 2200
set_option maxHeartbeats 40000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker ComplexOrder

/-- The outcome-forgotten response to the fixed reference question, on the
same tagged data and memory register as the real source. -/
noncomputable def retainedReferenceChannel {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (reference : Question 9) :
    Superop (Qubits n) (RetainedBasis n) :=
  krausApply (retainedRecordOperator S κ L first B anchor reference)

theorem retainedReferenceChannel_isChannel {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (reference : Question 9) :
    IsChannel (retainedReferenceChannel S κ L first B anchor reference) := by
  let K := retainedRecordOperator S κ L first B anchor reference
  let e := (Fintype.equivFin (SourceRecord S κ L first)).symm
  refine ⟨Fintype.card (SourceRecord S κ L first), K ∘ e, ?_, ?_⟩
  · change (∑ r, ((K ∘ e) r)ᴴ * (K ∘ e) r) = 1
    rw [show (∑ r, ((K ∘ e) r)ᴴ * (K ∘ e) r) = ∑ r, (K r)ᴴ * K r from
      Equiv.sum_comp e (fun r => (K r)ᴴ * K r)]
    exact retainedRecordOperator_krausFamily S κ L first B anchor reference
  · intro ρ
    exact (Equiv.sum_comp e (fun r => K r * ρ * (K r)ᴴ)).symm

/-- The hidden orientation and residual memory are produced by a fixed
physical instrument before any fresh preparation labels are supplied. -/
theorem retainedReferenceChannel_memoryInstrument {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (reference : Question 9) :
    let Φ := retainedReferenceChannel S κ L first B anchor reference
    (∀ b : Bool, ∃ (m : ℕ) (K : (Qubits 9 × Fin m) → Matrix (Bool × RetainedMemory n) (Qubits n) ℂ),
      ∀ ρ, sourceMemorySector (Φ ρ) b = krausApply K ρ) ∧
    (∀ ρ, (sourceMemorySector (Φ ρ) false + sourceMemorySector (Φ ρ) true).trace = ρ.trace) := by
  let Φ := retainedReferenceChannel S κ L first B anchor reference
  have hΦ : IsChannel Φ := retainedReferenceChannel_isChannel S κ L first B anchor reference
  exact ⟨sourceMemorySector_kraus_of_channel Φ hΦ, sourceMemorySector_channel_trace Φ hΦ⟩

private noncomputable def twirlAmplitude : ℂ := ↑(Real.sqrt ((1 / 2 : ℝ)^19))

private theorem twirlAmplitude_gram : star twirlAmplitude * twirlAmplitude = ((1 / 2 : ℝ)^19 : ℝ) := by
  unfold twirlAmplitude
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (by positivity)]

private theorem twirlAmplitude_coin_weight : (Fintype.card IdealTwirlCoins : ℂ) *
    (star twirlAmplitude * twirlAmplitude) = 1 := by
  have h : Fintype.card IdealTwirlCoins = 2^19 := by
    change Fintype.card (Bool × (Fin 18 → Bool)) = _
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    decide
  rw [twirlAmplitude_gram, h]
  norm_num

/-- The ideal answer's Kraus matrix implements the independently randomized
native twirl followed by the actual conjugation-aware answer projector. -/
noncomputable def nativeIdealBranchOperator {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9)
    (v : Qubits 9) (p : IdealTwirlCoins × SourceRecord S κ L first) :
    Matrix (RetainedBasis n) (Qubits n) ℂ :=
  projectedTwirlOperator twirlAmplitude (fun b => sourceExtractionProjector axes b (RetainedMemory n))
    (fun coins => retainedWordOperator (nativeIdealTwirlWord n coins))
    (retainedRecordOperator S κ L first B anchor reference) v p

noncomputable def nativeIdealSourceBranch {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9)
    (v : Qubits 9) : Superop (Qubits n) (RetainedBasis n) :=
  krausApply (nativeIdealBranchOperator S κ L first B anchor axes reference v)

/-- The independent twirl and complete retained measurement give a
trace-preserving Kraus instrument for arbitrary input operators. -/
theorem nativeIdealBranchOperator_krausFamily {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9) :
    IsKrausFamily (fun p : Qubits 9 × (IdealTwirlCoins × SourceRecord S κ L first) =>
      nativeIdealBranchOperator S κ L first B anchor axes reference p.1 p.2) := by
  let P (b : Qubits 9) : Matrix (RetainedBasis n) (RetainedBasis n) ℂ :=
    sourceExtractionProjector axes b (RetainedMemory n)
  let U (coins : IdealTwirlCoins) := retainedWordOperator (nativeIdealTwirlWord n coins)
  let K := retainedRecordOperator S κ L first B anchor reference
  have hP (b : Qubits 9) : (P b)ᴴ = P b := sourceExtractionProjector_hermitian axes b (RetainedMemory n)
  have hP₂ (b : Qubits 9) : P b * P b = P b := sourceExtractionProjector_idempotent axes b (RetainedMemory n)
  have hSum : ∑ b, P b = 1 := sourceExtractionProjector_sum axes
  have hU (coins : IdealTwirlCoins) : (U coins)ᴴ * U coins = 1 := retainedWordOperator_unitary _
  have hK : IsKrausFamily K := retainedRecordOperator_krausFamily S κ L first B anchor reference
  change IsKrausFamily (fun p : Qubits 9 × (IdealTwirlCoins × SourceRecord S κ L first) =>
    projectedTwirlOperator twirlAmplitude P U K p.1 p.2)
  exact projectedTwirlOperator_krausFamily twirlAmplitude P U K hP hP₂ hSum hU hK twirlAmplitude_coin_weight

private theorem retainedLayoutMatrix_inverse {n : ℕ} (X : Matrix (RetainedBasis n) (RetainedBasis n) ℂ) :
    retainedLayoutMatrix (X.submatrix (retainedLayoutBasis n) (retainedLayoutBasis n)) = X := by
  ext x y
  let e := retainedLayoutBasis n
  change X (e (e.symm x)) (e (e.symm y)) = X x y
  rw [e.apply_symm_apply, e.apply_symm_apply]

/-- The ideal branch superoperator is exactly the reference first response,
the physical Pauli twirl and flag dephasing, and the output label projector. -/
theorem nativeIdealSourceBranch_projector {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9)
    (v : Qubits 9) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let P := sourceExtractionProjector axes v (RetainedMemory n)
    nativeIdealSourceBranch S κ L first B anchor axes reference v ρ =
      P * dephaseDepolarizedSource (retainedReferenceChannel S κ L first B anchor reference ρ) * P := by
  let P (b : Qubits 9) := sourceExtractionProjector axes b (RetainedMemory n)
  let R := retainedRecordOperator S κ L first B anchor reference
  let U (coins : IdealTwirlCoins) := retainedWordOperator (nativeIdealTwirlWord n coins)
  let X := retainedReferenceChannel S κ L first B anchor reference ρ
  have hAvg := retainedIdealTwirlWord_average (X.submatrix (retainedLayoutBasis n) (retainedLayoutBasis n))
  rw [retainedLayoutMatrix_inverse] at hAvg
  change (1 / 2 : ℝ)^19 • (∑ coins, U coins * X * (U coins)ᴴ) = dephaseDepolarizedSource X at hAvg
  have hK := projectedTwirlOperator_apply twirlAmplitude P U R
    (fun b => sourceExtractionProjector_hermitian axes b _) v ρ
  change krausApply (projectedTwirlOperator twirlAmplitude P U R v) ρ = P v * dephaseDepolarizedSource X * P v
  rw [hK, twirlAmplitude_gram]
  change P v * ((1 / 2 : ℝ)^19 • (∑ coins, U coins * X * (U coins)ᴴ)) * P v = _
  rw [hAvg]

private theorem fixedRecordTwirl_apply {A B V C R : Type*} [Fintype A] [Fintype B] [Fintype C]
    (c : ℂ) (P : V → Matrix B B ℂ) (U : C → Matrix B B ℂ) (K : R → Matrix B A ℂ)
    (hP : ∀ v, (P v)ᴴ = P v) (v : V) (r : R) (ρ : Matrix A A ℂ) :
    (∑ j, projectedTwirlOperator c P U K v (j,r) * ρ *
      (projectedTwirlOperator c P U K v (j,r))ᴴ) =
      P v * ((star c * c) • ∑ j, U j * (K r * ρ * (K r)ᴴ) * (U j)ᴴ) * P v := by
  have hOne (j : C) : projectedTwirlOperator c P U K v (j,r) * ρ *
      (projectedTwirlOperator c P U K v (j,r))ᴴ =
      (star c * c) • (P v * (U j * (K r * ρ * (K r)ᴴ) * (U j)ᴴ) * P v) := by
    simp only [projectedTwirlOperator, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hP,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  simp only [hOne, ← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]

/-- Averaging the independent native twirl keeps this exact encrypted
reference packet and its full raw first response. -/
theorem nativeIdealSourceBranch_fixedRecord_projector {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9)
    (v : Qubits 9) (r : SourceRecord S κ L first) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let P := sourceExtractionProjector axes v (RetainedMemory n)
    let R := retainedRecordOperator S κ L first B anchor reference r
    (∑ c : IdealTwirlCoins, let K := nativeIdealBranchOperator S κ L first B anchor axes reference v (c,r)
      K * ρ * Kᴴ) = P * dephaseDepolarizedSource (R * ρ * Rᴴ) * P := by
  intro P R
  let U (coins : IdealTwirlCoins) := retainedWordOperator (nativeIdealTwirlWord n coins)
  let X := R * ρ * Rᴴ
  have hAvg := retainedIdealTwirlWord_average (X.submatrix (retainedLayoutBasis n) (retainedLayoutBasis n))
  rw [retainedLayoutMatrix_inverse] at hAvg
  change (1 / 2 : ℝ)^19 • (∑ coins, U coins * X * (U coins)ᴴ) = dephaseDepolarizedSource X at hAvg
  have hK := fixedRecordTwirl_apply twirlAmplitude
    (fun v => sourceExtractionProjector axes v (RetainedMemory n)) U
    (retainedRecordOperator S κ L first B anchor reference)
    (fun u => sourceExtractionProjector_hermitian axes u _) v r ρ
  rw [twirlAmplitude_gram] at hK
  change (∑ c : IdealTwirlCoins, let K := nativeIdealBranchOperator S κ L first B anchor axes reference v (c,r)
    K * ρ * Kᴴ) = P * ((1 / 2 : ℝ)^19 • (∑ c, U c * X * (U c)ᴴ)) * P at hK
  rw [← hAvg]
  exact hK

private theorem nativeIdealSourceProjector_memory {n : ℕ} (axes : Fin 9 → Axis)
    (v : Qubits 9) (X : Matrix (RetainedBasis n) (RetainedBasis n) ℂ) :
    let P := sourceExtractionProjector axes v (RetainedMemory n)
    P * dephaseDepolarizedSource X * P = (1 / 512 : ℂ) •
      (sourceBankState axes v ⊗ₖ sourceMemorySector X false +
        (sourceBankState axes v).map star ⊗ₖ sourceMemorySector X true) := by
  intro P
  let A := sourceBankState axes v
  let B := A.map star
  have hA : A * A = A := by simp only [A, sourceBankState_mul, if_true]
  have hB : B * B = B := by
    dsimp only [B, A]
    simp only [sourceBankState_conj, sourceBankState_mul, if_true]
  have hFactor : dephaseDepolarizedSource X = (1 / (Fintype.card (Qubits 9) : ℂ)) •
      ((1 : Matrix (Qubits 9) (Qubits 9) ℂ) ⊗ₖ (sourceMemorySector X false + sourceMemorySector X true)) := by
    simp only [dephaseDepolarizedSource, sourceMemorySector, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← smul_add, Matrix.kronecker_add]
  change sourceExtractionProjector axes v (RetainedMemory n) * dephaseDepolarizedSource X *
    sourceExtractionProjector axes v (RetainedMemory n) = _
  rw [hFactor]
  have h := idealSource_label_branch X A B hA hB
  dsimp only at h
  have hCard : Fintype.card (Qubits 9) = 512 := by
    change Fintype.card (Fin 9 → Bool) = _
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    decide
  rw [hCard] at h ⊢
  exact h

/-- The two copied flag sectors split at one fixed original first response.
The memory state in each sector is independent of all nine new labels. -/
theorem nativeIdealSourceBranch_fixedRecord_memory {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9)
    (v : Qubits 9) (r : SourceRecord S κ L first) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let R := retainedRecordOperator S κ L first B anchor reference r
    let X := R * ρ * Rᴴ
    (∑ c : IdealTwirlCoins, let K := nativeIdealBranchOperator S κ L first B anchor axes reference v (c,r)
      K * ρ * Kᴴ) = (1 / 512 : ℂ) •
      (sourceBankState axes v ⊗ₖ sourceMemorySector X false +
        (sourceBankState axes v).map star ⊗ₖ sourceMemorySector X true) :=
  (nativeIdealSourceBranch_fixedRecord_projector S κ L first B anchor axes reference v r ρ).trans
    (nativeIdealSourceProjector_memory axes v _)

/-- At a pristine site the freshly supplied data and answer have the uniform
label law, and the two residual memory maps depend only on the fixed reference. -/
theorem nativeIdealSourceBranch_memory {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9)
    (v : Qubits 9) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let X := retainedReferenceChannel S κ L first B anchor reference ρ
    nativeIdealSourceBranch S κ L first B anchor axes reference v ρ = (1 / 512 : ℂ) •
      (sourceBankState axes v ⊗ₖ sourceMemorySector X false +
        (sourceBankState axes v).map star ⊗ₖ sourceMemorySector X true) := by
  dsimp only
  rw [nativeIdealSourceBranch_projector]
  exact nativeIdealSourceProjector_memory axes v _

/-- The native ideal branch operator reproduces the physically measured fresh
answer, including its probability and the original retained residual. -/
theorem nativeIdealSourceBranch_actual {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (reference : Question 9) (v : Qubits 9) :
    let ψ := runLayered prep (zeroState n)
    nativeIdealSourceBranch S κ L first B anchor axes reference v (Matrix.vecMulVec ψ (star ψ)) =
      measureRetainedLabel n axes (nativeDephaseTwirl
        (physicalRetainedSourceDensity S κ L first B prep anchor reference)) v := by
  dsimp only
  rw [nativeIdealSourceBranch_projector, measureRetainedLabel_ideal_branch]
  · congr 3
    simp only [retainedReferenceChannel, krausApply, physicalRetainedSourceDensity, retainedLayoutMatrix_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, retainedRecordOperator_mulVec]
    ext x y
    rfl
  · exact physicalRetainedSourceDensity_clean S κ L first B prep anchor reference

end QSampVerif.HNTest.NativeLabel
