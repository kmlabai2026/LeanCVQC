import Theorems.Lem_QSampVerif_NativeMarkedContinuationDispatch
import Theorems.Lem_QSampVerif_NativeMarkedReentry

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice

/-- The kept-call compiler is a physical gate word and stores both the
G/B and reconstructed-label records outside the reused extraction chart. -/
def nativeMarkedKeepCompiler {n m : ℕ} (L : MarkedKeepLayout n m)
    (C : MarkedContinuationLayout n m) (R : MarkedReentryLayout n m)
    (B : RoundStep n) (anchor : Fin 9) : Layered m :=
  singletonLayers (L.circuit B anchor defectDispatchSettings [] ++ C.circuit ++ R.circuit B anchor)

theorem nativeMarkedKeepCompiler_run {n m : ℕ} (L : MarkedKeepLayout n m)
    (C : MarkedContinuationLayout n m) (R : MarkedReentryLayout n m)
    (B : RoundStep n) (anchor : Fin 9) (ψ : QState m) :
    runLayered (nativeMarkedKeepCompiler L C R B anchor) ψ =
      runLayered (R.circuit B anchor) (runLayered C.circuit (runLayered (L.circuit B anchor defectDispatchSettings []) ψ)) := by
  unfold nativeMarkedKeepCompiler
  rw [singletonLayers_run]
  exact (List.foldl_append ..).trans (congrArg (runLayered (R.circuit B anchor)) (List.foldl_append ..))

theorem nativeMarkedKeepCompiler_valid {n m : ℕ} (L : MarkedKeepLayout n m)
    (C : MarkedContinuationLayout n m) (R : MarkedReentryLayout n m) (B : RoundStep n) (anchor : Fin 9) :
    ∀ l ∈ nativeMarkedKeepCompiler L C R B anchor, LayerOk l := singletonLayers_layerOk _

theorem nativeMarkedExtraction_size_le {n : ℕ} (B : RoundStep n) (anchor : Fin 9) :
    numInstr (nativeMarkedExtraction B anchor) ≤
      numInstr (flaggedPauliDilation B anchor) + parityFactorBudget B + 31 := by
  have h := nativeDephasingReadoutWord_size B anchor
    (Steane.embedCircuit (selectorWire (n + 1) regularTagCount) retainedDataTagCircuit) (2 : Fin 3) false
  have hChart : numInstr retainedDataTagCircuit = 27 := by decide
  rw [NativeRoutedLookup.embedCircuit_numInstr, hChart] at h
  change numInstr (nativeMarkedExtraction B anchor) ≤ _ at h
  omega

/-- Resources per kept call, with both fixed-width tables and the literal
inverse extractor counted, are linear in the extraction word size. -/
theorem nativeMarkedKeepCompiler_size_le {n m : ℕ} (L : MarkedKeepLayout n m)
    (C : MarkedContinuationLayout n m) (R : MarkedReentryLayout n m) (B : RoundStep n) (anchor : Fin 9) :
    numInstr (nativeMarkedKeepCompiler L C R B anchor) ≤
      8 * (numInstr (flaggedPauliDilation B anchor) + parityFactorBudget B + 31) +
      (5^9 * 2^9 * 96066 * (2 * (2 + 35 * (126 * 38 + 92)) + 75) + 158) + 2 +
      ((123 * 5^9 * 2^20 * 48888) * (2 * (2 + 35 * (126 * 55 + 92)) + 75)) + 18 := by
  have hAppend {k : ℕ} (u w : Layered k) : numInstr (u ++ w) = numInstr u + numInstr w := by simp [numInstr]
  have hMeasurement := markedMeasurementCircuit_numInstr_le L.defect L.outcome defectDispatchSettings
  rw [defectDispatchSettings_length] at hMeasurement
  have hContinue := C.circuit_size_le
  have hReentry := R.circuit_size_le B anchor
  have hExtract := nativeMarkedExtraction_size_le B anchor
  unfold nativeMarkedKeepCompiler
  rw [singletonLayers_numInstr]
  simp only [MarkedKeepLayout.circuit, hAppend, NativeRoutedLookup.embedCircuit_numInstr]
  have hRelease (i j : Fin m) (h : i ≠ j) : numInstr (releaseMarkedOutcome i j h) = 2 := rfl
  simp only [hRelease, show numInstr ([] : Layered (regularTagWidth n)) = 0 from rfl, Nat.add_zero]
  omega

end QSampVerif.HNTest.NativeLabel
