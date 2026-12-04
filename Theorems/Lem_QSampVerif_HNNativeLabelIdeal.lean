import Theorems.Lem_QSampVerif_HNNativeLabelChannel
import Theorems.Lem_QSampVerif_HNNativeTwirlCpa

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePauliTag
open scoped Matrix Kronecker ComplexOrder

private def reportMemoryWire (n : ℕ) (i : Fin 9) : RetainedMemoryWire n :=
  ⟨(retainedLabelLayout n).report i,
    fun ⟨j, h⟩ => (retainedLabelLayout n).reportOffData i j h.symm,
    (retainedLabelLayout n).reportOffFlag i⟩

private noncomputable def reportMask (n : ℕ) :
    Matrix (Qubits 9 × (Bool × RetainedMemory n)) (Qubits 9 × (Bool × RetainedMemory n)) ℂ := by
  classical
  exact (1 : Matrix (Qubits 9) (Qubits 9) ℂ) ⊗ₖ
    Matrix.diagonal (fun p : Bool × RetainedMemory n =>
      if ∀ i, p.2 (reportMemoryWire n i) = false then 1 else 0)

private theorem reportMask_diagonal (n : ℕ) :
    reportMask n = Matrix.diagonal (fun p : Qubits 9 × (Bool × RetainedMemory n) =>
      if ∀ i, p.2.2 (reportMemoryWire n i) = false then 1 else 0) := by
  classical
  ext ⟨x, b, d⟩ ⟨y, e, f⟩
  by_cases hx : x = y <;> by_cases hb : b = e <;> by_cases hd : d = f <;>
    simp [reportMask, hx, hb, hd]

private theorem reportMask_commutes {n : ℕ} (axes : Fin 9 → Axis) (v : Qubits 9) :
    Commute (reportMask n) (sourceExtractionProjector axes v (RetainedMemory n)) := by
  classical
  unfold Commute SemiconjBy sourceExtractionProjector reportMask
  simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hc (b : Bool) :
      Matrix.diagonal (fun p : Bool × RetainedMemory n =>
        if ∀ i, p.2 (reportMemoryWire n i) = false then (1 : ℂ) else 0) *
        flagProjector (RetainedMemory n) b =
      flagProjector (RetainedMemory n) b *
        Matrix.diagonal (fun p : Bool × RetainedMemory n =>
          if ∀ i, p.2 (reportMemoryWire n i) = false then (1 : ℂ) else 0) := by
    unfold flagProjector
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext p
    exact mul_comm _ _
  rw [hc, hc]

/-- Restoring the clean memory slots after extracting their nine fresh
classical bits keeps the output in the same memory space as the ideal source. -/
noncomputable def retainedAnswerBlock {n : ℕ} (v : Qubits 9)
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    Matrix (Qubits 9 × (Bool × RetainedMemory n)) (Qubits 9 × (Bool × RetainedMemory n)) ℂ :=
  reportMask n * retainedReportDensity v ρ * reportMask n

private theorem reportMask_conjTranspose (n : ℕ) : (reportMask n)ᴴ = reportMask n := by
  classical
  rw [reportMask_diagonal, Matrix.diagonal_conjTranspose]
  apply congrArg Matrix.diagonal
  funext p
  change star (if ∀ i, p.2.2 (reportMemoryWire n i) = false then (1 : ℂ) else 0) = _
  split <;> simp only [star_one,star_zero]

/-- Reading the label and clearing its original slots preserves
Hermiticity even on differences of incoming densities. -/
theorem retainedAnswerBlock_isHermitian {n : ℕ} (v : Qubits 9)
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) (hρ : ρ.IsHermitian) :
    (retainedAnswerBlock v ρ).IsHermitian := by
  have hSlice : (retainedReportDensity v ρ).IsHermitian := hρ.submatrix _
  simpa only [retainedAnswerBlock, reportMask_conjTranspose] using
    Matrix.isHermitian_mul_mul_conjTranspose (reportMask n) hSlice

set_option maxHeartbeats 1200000 in
/-- Reading the reported label and restoring its clean slots preserves
positive semidefiniteness for any incoming density. -/
theorem retainedAnswerBlock_posSemidef {n : ℕ} (v : Qubits 9)
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) (hρ : ρ.PosSemidef) :
    (retainedAnswerBlock v ρ).PosSemidef := by
  have hSlice : (retainedReportDensity v ρ).PosSemidef := hρ.submatrix _
  have h := hSlice.mul_mul_conjTranspose_same (reportMask n)
  rw [reportMask_conjTranspose] at h
  exact h

/-- The measured answer is held in its external record and the original
answer workspace has been reversibly cleared. -/
noncomputable def retainedRecordedKet {n : ℕ} (v : Qubits 9) (ψ : QState (regularTagWidth n)) :
    Qubits 9 × (Bool × RetainedMemory n) → ℂ :=
  fun p => if ∀ i, ((retainedLayoutBasis n).symm p) ((retainedLabelLayout n).report i) = false then
    ψ (Steane.replaceBits (retainedLabelLayout n).report ((retainedLayoutBasis n).symm p) v) else 0

set_option maxHeartbeats 1100000 in
/-- Reading and clearing the reconstructed answer on a pair of physical
kets produces the exact conditional matrix, including all references. -/
theorem retainedAnswerBlock_vecMulVec {n : ℕ} (v : Qubits 9) (ψ φ : QState (regularTagWidth n)) :
    retainedAnswerBlock v (Matrix.vecMulVec ψ (star φ)) =
      Matrix.vecMulVec (retainedRecordedKet v ψ) (star (retainedRecordedKet v φ)) := by
  classical
  ext p q
  unfold retainedAnswerBlock retainedReportDensity retainedRecordedKet
  rw [reportMask_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.submatrix_apply,Matrix.vecMulVec_apply,Pi.star_apply]
  have hb (u : Qubits 9 × (Bool × RetainedMemory n)) (i : Fin 9) :
      (retainedLayoutBasis n).symm u ((retainedLabelLayout n).report i) = u.2.2 (reportMemoryWire n i) := by
    exact retainedLayoutBasis_symm_memory u (reportMemoryWire n i)
  simp only [hb]
  split <;> split <;> simp_all

private theorem reportMask_mulVec_slice {n : ℕ} (v : Qubits 9) (ψ : QState (regularTagWidth n)) :
    reportMask n *ᵥ (fun p => reportSlice (retainedLabelLayout n) v ψ ((retainedLayoutBasis n).symm p)) =
      retainedRecordedKet v ψ := by
  rw [reportMask_diagonal]
  funext p
  rw [Matrix.mulVec_diagonal]
  have h (i : Fin 9) :
      (retainedLayoutBasis n).symm p ((retainedLabelLayout n).report i) = p.2.2 (reportMemoryWire n i) :=
    retainedLayoutBasis_symm_memory p (reportMemoryWire n i)
  simp only [retainedRecordedKet,h,reportSlice]
  split <;> simp only [zero_mul,one_mul]

/-- The native retained source has no mass outside the clean auxiliary
registers that are reused by the reconstructed answer. -/
def RetainedCleanDensity {n : ℕ}
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) : Prop :=
  ∀ x y j, x (cleanWire (n + 1) regularTagCount j) = true ∨
    y (cleanWire (n + 1) regularTagCount j) = true → ρ x y = 0

private theorem retainedLabel_report_isClean {n : ℕ} (i : Fin 9) :
    (retainedLabelLayout n).report i =
      cleanWire (n + 1) regularTagCount ((Fin.castLEEmb (by decide : 10 ≤ regularTagCount)) i.succ) :=
  rfl

private theorem replaceBits_id_of {m k : ℕ} (e : Fin k ↪ Fin m) (x : Qubits m)
    (v : Qubits k) (h : ∀ i, x (e i) = v i) : Steane.replaceBits e x v = x := by
  funext j
  by_cases he : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := he
    rw [Steane.replaceBits_inside, h]
  · exact Steane.replaceBits_outside _ _ _ _ he

theorem retainedAnswerBlock_zero {n : ℕ}
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ)
    (hρ : RetainedCleanDensity ρ) :
    retainedAnswerBlock (fun _ => false) ρ = retainedLayoutMatrix ρ := by
  classical
  ext ⟨x, b, d⟩ ⟨y, e, f⟩
  unfold retainedAnswerBlock retainedReportDensity retainedLayoutMatrix
  rw [reportMask_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.submatrix_apply]
  let x' := (retainedLayoutBasis n).symm (x, b, d)
  let y' := (retainedLayoutBasis n).symm (y, e, f)
  change ((if ∀ i, d (reportMemoryWire n i) = false then 1 else 0) *
        ρ (Steane.replaceBits (retainedLabelLayout n).report x' (fun _ => false))
          (Steane.replaceBits (retainedLabelLayout n).report y' (fun _ => false))) *
      (if ∀ i, f (reportMemoryWire n i) = false then 1 else 0) = ρ x' y'
  have hX (i : Fin 9) : x' ((retainedLabelLayout n).report i) = d (reportMemoryWire n i) :=
    retainedLayoutBasis_symm_memory (x, b, d) (reportMemoryWire n i)
  have hY (i : Fin 9) : y' ((retainedLabelLayout n).report i) = f (reportMemoryWire n i) :=
    retainedLayoutBasis_symm_memory (y, e, f) (reportMemoryWire n i)
  by_cases hd : ∀ i, d (reportMemoryWire n i) = false
  · by_cases hf : ∀ i, f (reportMemoryWire n i) = false
    · rw [if_pos hd, if_pos hf, one_mul, mul_one, replaceBits_id_of _ _ _ (fun i => (hX i).trans (hd i)),
        replaceBits_id_of _ _ _ (fun i => (hY i).trans (hf i))]
    · simp only [hf, if_false, mul_zero]
      push Not at hf
      rcases hf with ⟨j, hj⟩
      have h := (hY j).trans (Bool.eq_true_of_not_eq_false hj)
      rw [retainedLabel_report_isClean] at h
      exact (hρ x' y' _ (Or.inr h)).symm
  · simp only [hd, if_false, zero_mul]
    push Not at hd
    rcases hd with ⟨j, hj⟩
    have h := (hX j).trans (Bool.eq_true_of_not_eq_false hj)
    rw [retainedLabel_report_isClean] at h
    exact (hρ x' y' _ (Or.inl h)).symm

set_option maxHeartbeats 2000000 in
/-- For every clean native incoming ket, writing the fresh label and
restoring its work cells realizes the paper's retained projector
including its amplitude phase and residual memory. -/
theorem retainedRecordedKet_reconstruction {n : ℕ} (axes : Fin 9 → Axis) (v : Qubits 9)
    (ψ : QState (regularTagWidth n))
    (hψ : ∀ x j, x (cleanWire (n + 1) regularTagCount j) = true → ψ x = 0) :
    retainedRecordedKet v (runLayered (reconstructionCircuit (retainedLabelLayout n) axes) ψ) =
      sourceExtractionProjector axes v (RetainedMemory n) *ᵥ (ψ ∘ (retainedLayoutBasis n).symm) := by
  rw [← reportMask_mulVec_slice]
  rw [retainedReconstruction_projector axes ψ v hψ,Matrix.mulVec_mulVec,(reportMask_commutes axes v).eq,
    ← Matrix.mulVec_mulVec,reportMask_mulVec_slice]
  have hZero : retainedRecordedKet (fun _ => false) ψ = ψ ∘ (retainedLayoutBasis n).symm := by
    funext p
    let x := (retainedLayoutBasis n).symm p
    change (if ∀ i, x ((retainedLabelLayout n).report i) = false then
      ψ (Steane.replaceBits (retainedLabelLayout n).report x (fun _ => false)) else 0) = ψ x
    by_cases hc : ∀ i, x ((retainedLabelLayout n).report i) = false
    · rw [if_pos hc,replaceBits_id_of _ _ _ hc]
    · rw [if_neg hc]
      push Not at hc
      obtain ⟨j,hj⟩ := hc
      exact (hψ x _ (by rw [← retainedLabel_report_isClean]; exact Bool.eq_true_of_not_eq_false hj)).symm
  rw [hZero]


private theorem dyad_clean {n : ℕ} (ψ φ : QState (regularTagWidth n))
    (hψ : ∀ x j, x (cleanWire (n + 1) regularTagCount j) = true → ψ x = 0)
    (hφ : ∀ x j, x (cleanWire (n + 1) regularTagCount j) = true → φ x = 0) :
    RetainedCleanDensity (Matrix.vecMulVec ψ (star φ)) := by
  intro x y j h
  rcases h with hx | hy
  · simp [Matrix.vecMulVec_apply, hψ x j hx]
  · simp [Matrix.vecMulVec_apply, hφ y j hy]

private theorem retainedAnswerBlock_dyad {n : ℕ} (axes : Fin 9 → Axis) (v : Qubits 9)
    (ψ φ : QState (regularTagWidth n))
    (hψ : ∀ x j, x (cleanWire (n + 1) regularTagCount j) = true → ψ x = 0)
    (hφ : ∀ x j, x (cleanWire (n + 1) regularTagCount j) = true → φ x = 0) :
    let J := reconstructionCircuit (retainedLabelLayout n) axes
    let P := sourceExtractionProjector axes v (RetainedMemory n)
    retainedAnswerBlock v (nativeWordChannel J (Matrix.vecMulVec ψ (star φ))) =
      P * retainedLayoutMatrix (Matrix.vecMulVec ψ (star φ)) * P := by
  dsimp only
  rw [← retainedAnswerBlock_zero _ (dyad_clean ψ φ hψ hφ)]
  unfold retainedAnswerBlock
  rw [retainedReconstruction_dyad axes v ψ φ hψ hφ, sourceExtractionProjector_hermitian]
  let P := sourceExtractionProjector axes v (RetainedMemory n)
  let R := reportMask n
  let D := retainedReportDensity (fun _ => false) (Matrix.vecMulVec ψ (star φ))
  have hPR : R * P = P * R := (reportMask_commutes axes v).eq
  change R * (P * D * P) * R = P * (R * D * R) * P
  calc
    _ = (R * P) * D * (P * R) := by simp only [Matrix.mul_assoc]
    _ = (P * R) * D * (R * P) := congrArg₂ (fun a b => a * D * b) hPR hPR.symm
    _ = _ := by simp only [Matrix.mul_assoc]

private noncomputable def cleanDelta {n : ℕ} (x : Qubits (regularTagWidth n)) :
    QState (regularTagWidth n) := by
  classical
  exact fun y => if y = x ∧ ∀ j, y (cleanWire (n + 1) regularTagCount j) = false then 1 else 0

private theorem cleanDelta_clean {n : ℕ} (x y : Qubits (regularTagWidth n)) (j : Fin regularTagCount)
    (hy : y (cleanWire (n + 1) regularTagCount j) = true) : cleanDelta x y = 0 := by
  classical
  exact if_neg (fun h => Bool.false_ne_true ((h.2 j).symm.trans hy))

private theorem cleanDensity_dyad_sum {n : ℕ}
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ)
    (hρ : RetainedCleanDensity ρ) :
    ρ = ∑ x : Qubits (regularTagWidth n), ∑ y : Qubits (regularTagWidth n),
      ρ x y • Matrix.vecMulVec (cleanDelta x) (star (cleanDelta y)) := by
  classical
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, cleanDelta, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · by_cases ha : ∀ j, a (cleanWire (n + 1) regularTagCount j) = false
      · by_cases hb : ∀ j, b (cleanWire (n + 1) regularTagCount j) = false
        · simp [ha, hb]
        · push Not at hb
          obtain ⟨j, hj⟩ := hb
          simp [hρ a b j (Or.inr (Bool.eq_true_of_not_eq_false hj))]
      · push Not at ha
        obtain ⟨j, hj⟩ := ha
        simp [hρ a b j (Or.inl (Bool.eq_true_of_not_eq_false hj))]
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

private theorem submatrix_sum {ι κ I : Type*} [Fintype I]
    (f : I → Matrix ι ι ℂ) (e : κ → ι) :
    (∑ i, f i).submatrix e e = ∑ i, (f i).submatrix e e := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.submatrix_apply]

private theorem submatrix_smul_apply {ι κ : Type*} (z : ℂ) (A : Matrix ι ι ℂ) (e : κ → ι) :
    (z • A).submatrix e e = z • A.submatrix e e := rfl

/-- Native readout, equipped with the same answer and memory domains as the
ideal channel, agrees with the double-sided source projector on any clean
input density. -/
theorem retainedAnswerBlock_projector {n : ℕ} (axes : Fin 9 → Axis) (v : Qubits 9)
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ)
    (hρ : RetainedCleanDensity ρ) :
    let J := reconstructionCircuit (retainedLabelLayout n) axes
    let P := sourceExtractionProjector axes v (RetainedMemory n)
    retainedAnswerBlock v (nativeWordChannel J ρ) = P * retainedLayoutMatrix ρ * P := by
  classical
  let J := reconstructionCircuit (retainedLabelLayout n) axes
  let P := sourceExtractionProjector axes v (RetainedMemory n)
  have hSum := cleanDensity_dyad_sum ρ hρ
  change retainedAnswerBlock v (nativeWordChannel J ρ) = P * retainedLayoutMatrix ρ * P
  rw [hSum]
  have hScalar (z : ℂ) (D : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
      nativeWordChannel J (z • D) = z • nativeWordChannel J D := by
    simp [nativeWordChannel]
  simp only [map_sum, hScalar]
  have hLin (M : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
      retainedAnswerBlock v M =
        reportMask n * retainedReportDensity v M * reportMask n := rfl
  simp only [hLin, retainedReportDensity, retainedLayoutMatrix, submatrix_sum,
    submatrix_smul_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => congrArg (ρ x y • ·) ?_
  exact retainedAnswerBlock_dyad axes v _ _ (cleanDelta_clean x) (cleanDelta_clean y)

/-- The input to the native replacement measurement, after the eighteen
data averages and the separate flag dephasing. -/
noncomputable def nativeDephaseTwirl {n : ℕ}
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ :=
  fairNativeWord (bitPhaseWord (retainedFlagWire n)) (sourceTwirlPrefix (nativeTwirlGenerator n) 18 ρ)

theorem nativeDephaseTwirl_clean {n : ℕ}
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ)
    (hρ : RetainedCleanDensity ρ) : RetainedCleanDensity (nativeDephaseTwirl ρ) := by
  classical
  intro x y j h
  have hj : cleanWire (n + 1) regularTagCount j ∉ Set.range (retainedDataEmbedding n) := by
    rintro ⟨i, hi⟩
    have hVal := congrArg Fin.val hi
    change i.val + 1 + 1 = 58 + (n + 1) + j.val at hVal
    omega
  rw [nativeDephaseTwirl, nativeFullTwirl_uniformData_dephasedFlag]
  split
  · simp only [uniformOnWires, Matrix.of_apply]
    split
    · rw [Finset.sum_eq_zero, mul_zero]
      intro r _
      apply hρ _ _ j
      rw [Steane.replaceBits_outside _ _ _ _ hj, Steane.replaceBits_outside _ _ _ _ hj]
      exact h
    · rfl
  · rfl

theorem physicalRetainedSourceDensity_clean {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (q : Question 9) :
    RetainedCleanDensity (physicalRetainedSourceDensity S κ L first B prep anchor q) := by
  intro x y j h
  simp only [physicalRetainedSourceDensity, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro r _
  exact dyad_clean _ _ (fun a i ha => retainedSignedDataChart_clean _ a i ha)
    (fun a i ha => retainedSignedDataChart_clean _ a i ha) x y j h

/-- The actual three native operations leave a classical answer and the
orientation-controlled projected state on the retained source. -/
noncomputable def nativeReconstructedIdealSource {n : ℕ} (axes : Fin 9 → Axis)
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    Matrix (Qubits 9 × (Qubits 9 × (Bool × RetainedMemory n)))
      (Qubits 9 × (Qubits 9 × (Bool × RetainedMemory n))) ℂ :=
  ∑ v : Qubits 9, Matrix.single v v (1 : ℂ) ⊗ₖ
    retainedAnswerBlock v (nativeWordChannel (reconstructionCircuit (retainedLabelLayout n) axes)
      (nativeDephaseTwirl ρ))

/-- Section 12's exact ideal preparation is the actual uniform data twirl,
flag average, and native projective readout of the retained reference state. -/
theorem nativeReconstructedIdealSource_eq {n : ℕ} (axes : Fin 9 → Axis)
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ)
    (hρ : RetainedCleanDensity ρ) :
    nativeReconstructedIdealSource axes ρ =
      idealSource retainedLayoutMatrix (sourceBankState axes) (fun v => (sourceBankState axes v).map star) ρ := by
  unfold nativeReconstructedIdealSource idealSource
  apply Finset.sum_congr rfl
  intro v _
  rw [retainedAnswerBlock_projector _ _ _ (nativeDephaseTwirl_clean ρ hρ),
    show retainedLayoutMatrix (nativeDephaseTwirl ρ) = dephaseDepolarizedSource (retainedLayoutMatrix ρ)
      from nativeDephaseTwirl_eq_ideal ρ]
  rfl

end QSampVerif.HNTest.NativeLabel
