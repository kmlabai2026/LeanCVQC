import Theorems.Lem_QSampVerif_HNNativePreparationProjector
import Theorems.Lem_QSampVerif_HNNativeRetainedDefectFlag
import Theorems.Lem_QSampVerif_HNPreparationSubexponential

set_option autoImplicit false
set_option maxRecDepth 4500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

theorem retainedLayoutState_bornWeight {n : ℕ} (ψ : MinusBasis 9 (Qubits n) → ℂ) :
    bornWeight (retainedLayoutState n ψ) = bornWeight ψ := by
  calc
    _ = bornWeight (retainedSignedDataChart n ψ) := by
      unfold bornWeight
      exact Fintype.sum_equiv (retainedLayoutBasis n).symm _ _ (fun _ => rfl)
    _ = _ := retainedSignedDataChart_bornWeight ψ

private theorem retainedLayoutState_complement {n : ℕ} (axes : Fin 9 → Axis) (lab : Str)
    (ψ : MinusBasis 9 (Qubits n) → ℂ) :
    retainedLayoutState n ((1 - canonicalPreparationProjector (Qubits n) axes lab) *ᵥ ψ) =
      (1 - sourceExtractionProjector axes (preparationBits lab) (RetainedMemory n)) *ᵥ
        retainedLayoutState n ψ := by
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, map_sub, retainedLayoutState_projector]

/-- Native bad readout amplitude, keeping only the computational basis
sector whose binary marker is false. -/
noncomputable def physicalBadAmplitude {n : ℕ} (axes : Fin 9 → Axis) (lab : Str)
    (ψ : MinusBasis 9 (Qubits n) → ℂ) : QState (regularTagWidth n) :=
  let L := retainedDefectLayout n (preparationBits lab)
  let φ := runLayered (defectCircuit L axes) (retainedSignedDataChart n ψ)
  fun x => if x (retainedDefectWire n) then 0 else φ x

private theorem physicalBadAmplitude_bornWeight {n : ℕ} (axes : Fin 9 → Axis) (lab : Str)
    (ψ : MinusBasis 9 (Qubits n) → ℂ) :
    bornWeight (physicalBadAmplitude axes lab ψ) =
      bornWeight ((1 - canonicalPreparationProjector (Qubits n) axes lab) *ᵥ ψ) := by
  let P := sourceExtractionProjector axes (preparationBits lab) (RetainedMemory n)
  have hBranch :
      (fun p => physicalBadAmplitude axes lab ψ ((retainedLayoutBasis n).symm p)) =
        (1 - P) *ᵥ retainedLayoutState n ψ := by
    have h := retainedDefectCircuit_projector axes (preparationBits lab) (retainedSignedDataChart n ψ)
      (retainedSignedDataChart_clean ψ) false
    refine Eq.trans ?_ h
    funext p
    let x := (retainedLayoutBasis n).symm p
    change (if x (retainedDefectWire n) then 0 else _) =
      if x (retainedDefectWire n) then 0 else _
    by_cases hx : x (retainedDefectWire n) = false
    · rw [show Function.update x (retainedDefectWire n) false = x by
        rw [← hx, Function.update_eq_self]]
    · have hx' := Bool.eq_true_of_not_eq_false hx
      simp [hx']
  calc
    _ = bornWeight (fun p => physicalBadAmplitude axes lab ψ ((retainedLayoutBasis n).symm p)) := by
      unfold bornWeight
      exact (Fintype.sum_equiv (retainedLayoutBasis n).symm _ _ (fun _ => rfl)).symm
    _ = bornWeight (retainedLayoutState n ((1 - canonicalPreparationProjector (Qubits n) axes lab) *ᵥ ψ)) := by
      rw [hBranch, retainedLayoutState_complement]
    _ = _ := retainedLayoutState_bornWeight _

/-- Actual probability of marking a physical bad branch in one source keep,
with the key, literal ciphertext and old raw reports all integrated out. -/
noncomputable def physicalSourceFailure {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder)
    (anchor : Fin 9) (axes : Fin 9 → Axis) : ℝ :=
  let ℓ := Question.frameWidth 9
  let q := (preparationQuestion 9 axes).fixedCode ℓ
  let input := compiledCHSHFirstState S κ L ℓ first q ψ
  let label (r : CompiledCHSHRecord S κ L ℓ first.outW.length) := decodedLabel S κ L ℓ r q decode
  ∑ r, bornWeight (physicalBadAmplitude axes (label r) (sourceSignedDilation B anchor *ᵥ input r))

local instance (k : ℕ) (A : Type*) [DecidableEq A] : DecidableEq (ChartWord k × A) :=
  inferInstanceAs (DecidableEq ((Fin k → ZMod 2) × A))

private theorem sourceComplement_transport {k : ℕ} {I M : Type*}
    [Fintype I] [Fintype M] [DecidableEq I] [DecidableEq M]
    (axes : Fin k → Axis) (v : Qubits k) (E : Matrix (Qubits k × (Bool × M)) I ℂ) (P : Matrix I I ℂ)
    (h : E * P = sourceExtractionProjector axes v M * E) :
    sourceExtractionComplement axes v M * E = E * (1 - P) := by
  simp only [sourceExtractionComplement, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h]

/-- The failure mass of the native binary preparation measurement is
exactly the quantitative rigidity loss for the source's compiled keep question. -/
theorem physicalSourceFailure_eq {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder)
    (anchor : Fin 9) (axes : Fin 9 → Axis) :
    physicalSourceFailure S κ L first B ψ decode anchor axes =
      sourceAttemptFailure S κ L first B ψ decode anchor axes := by
  simp only [physicalSourceFailure, sourceAttemptFailure, physicalBadAmplitude_bornWeight,
    sourceExtractionBranchFailure_bornWeight]
  apply Finset.sum_congr rfl
  intro r _
  let ℓ := Question.frameWidth 9
  let q := (preparationQuestion 9 axes).fixedCode ℓ
  let u := compiledCHSHFirstState S κ L ℓ first q ψ r
  let lab := decodedLabel S κ L ℓ r q decode
  let I := sourceSignedDilation B anchor
  let E := sourceCanonicalChart 9 (Qubits n)
  let P := canonicalPreparationProjector (Qubits n) axes lab
  let M := ChartWord 9 × MinusBasis 9 (Qubits n)
  let Q := sourceExtractionComplement axes (preparationBits lab) M
  have hC : Q * E = E * (1 - P) := sourceComplement_transport axes (preparationBits lab) E P
    (sourceCanonicalChart_preparation axes lab)
  change bornWeight ((1 - P) *ᵥ (I *ᵥ u)) = bornWeight (Q *ᵥ ((E * I) *ᵥ u))
  calc
    _ = bornWeight (E *ᵥ ((1 - P) *ᵥ (I *ᵥ u))) :=
      (bornWeight_isometry E (sourceCanonicalChart_isometry 9 (Qubits n)) _).symm
    _ = _ := by
      rw [Matrix.mulVec_mulVec (I *ᵥ u) E (1 - P), ← hC, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec u E I]

end QSampVerif.HNTest.NativeLabel
