import Theorems.Lem_QSampVerif_NativeSourceTwirlTape
import Theorems.Lem_QSampVerif_HNNativeSourceDecomposition
import Theorems.Lem_QSampVerif_SourceMarkedCounterStep

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePauliTag
open scoped Matrix

/-- The ideal branch averages the eighteen data Paulis and dephases
the orientation flag with an independent fair bit. -/
def nativeIdealMarkedMemoryWord (n : ℕ) (bits : Qubits 19) (phase : Bool) : Layered (regularTagWidth n) :=
  nativeTwirlOuterTapeWord n 18 false bits ++ (if phase then bitPhaseWord (retainedFlagWire n) else [])

theorem nativeIdealMarkedMemoryWord_average {n : ℕ} (ρ : RetainedDensity n) :
    (1 / 2 : ℝ) ^ 20 •
      (∑ w : Qubits 19 × Bool, nativeWordChannel (nativeIdealMarkedMemoryWord n w.1 w.2) ρ) =
      nativeDephaseTwirl ρ := by
  let P (bits : Qubits 19) := nativeWordChannel (nativeTwirlOuterTapeWord n 18 false bits) ρ
  let Z := nativeWordChannel (bitPhaseWord (retainedFlagWire n))
  have hAvg : ((1 / 2 : ℝ)^19) • (∑ t, P t) = sourceTwirlPrefix (nativeTwirlGenerator n) 18 ρ := by
    have h := nativeTwirlOuterTape_average n (18 : Fin 19) false ρ
    simpa only [P, Bool.false_eq_true, if_false, show (18 : Fin 19).val = 18 from rfl] using h
  have hSum :
      (∑ w : Qubits 19 × Bool, nativeWordChannel (nativeIdealMarkedMemoryWord n w.1 w.2) ρ) =
        (∑ t, P t) + Z (∑ t, P t) := by
    rw [Fintype.sum_prod_type, map_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    simp only [Fintype.sum_bool, nativeIdealMarkedMemoryWord, Bool.false_eq_true, if_false, if_true,
      nativeWordChannel_append, nativeWordChannel_nil, LinearMap.comp_apply, LinearMap.id_apply, P, Z]
    exact add_comm ..
  rw [hSum, nativeDephaseTwirl, fairNativeWord, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, ← hAvg]
  rw [map_smul, ← smul_add, smul_smul, mul_comm, ← pow_succ]

/-- A label-only family keeps its old response on one branch and
reconstructs on the other. An ideal or forced-axis family reconstructs. -/
def markedReconstructsLabel : SourceSubstitution SourceDefectFamily → Bool
  | .ideal => true
  | .paired f => f.1.1.isSome || f.1.2
  | .real | .abort => false

def nativeMarkedMemoryWord (n : ℕ) (policy : SourceSubstitution SourceDefectFamily)
    (bits : Qubits 19) (phase : Bool) : Layered (regularTagWidth n) :=
  match policy with
  | .ideal => nativeIdealMarkedMemoryWord n bits phase
  | .paired f => f.1.1.elim [] (fun i => nativeTwirlOuterTapeWord n i f.1.2 bits)
  | .real | .abort => []

/-- The physical continuation after the G/B bit has been moved to the
history bank. Old and newly reconstructed labels use distinct records. -/
def nativeMarkedContinuationWord (n : ℕ) (policy : SourceSubstitution SourceDefectFamily)
    (axes : Fin 9 → Axis) (bits : Qubits 19) (phase : Bool) : Layered (regularTagWidth n) :=
  nativeMarkedMemoryWord n policy bits phase ++
    (if markedReconstructsLabel policy then reconstructionCircuit (retainedLabelLayout n) axes else [])

theorem nativeMarkedContinuationWord_ideal_average {n : ℕ} (axes : Fin 9 → Axis) (ρ : RetainedDensity n) :
    (1 / 2 : ℝ)^20 • (∑ w : Qubits 19 × Bool,
      nativeWordChannel (nativeMarkedContinuationWord n .ideal axes w.1 w.2) ρ) =
        nativeWordChannel (reconstructionCircuit (retainedLabelLayout n) axes) (nativeDephaseTwirl ρ) := by
  let W := nativeWordChannel (reconstructionCircuit (retainedLabelLayout n) axes)
  change _ = W (nativeDephaseTwirl ρ)
  rw [← nativeIdealMarkedMemoryWord_average ρ, map_smul, map_sum]
  apply congrArg ((_ : ℝ) • ·)
  apply Finset.sum_congr rfl
  intro w _
  simp only [nativeMarkedContinuationWord, nativeMarkedMemoryWord, markedReconstructsLabel, if_true,
    nativeWordChannel_append, LinearMap.comp_apply, W]

/-- For a forced-axis family, the physical twirl prefix is exactly the
paper's signed family average, followed by the same requested reconstruction. -/
theorem nativeMarkedContinuationWord_forced_average {n : ℕ} (axes : Fin 9 → Axis)
    (f : SourceDefectFamily) (i : Fin 19) (hi : f.1.1 = some i) (ρ : RetainedDensity n) :
    (1 / 2 : ℝ)^19 • (∑ w : Qubits 19,
      nativeWordChannel (nativeMarkedContinuationWord n (.paired f) axes w false) ρ) =
      nativeWordChannel (reconstructionCircuit (retainedLabelLayout n) axes)
        (sourceTwirlPrefix (nativeTwirlGenerator n) i.val (if f.1.2 then nativeTwirlGenerator n i.val ρ else ρ)) := by
  let W := nativeWordChannel (reconstructionCircuit (retainedLabelLayout n) axes)
  change _ = W _
  rw [← nativeTwirlOuterTape_average n i f.1.2 ρ, map_smul, map_sum]
  apply congrArg ((_ : ℝ) • ·)
  apply Finset.sum_congr rfl
  intro w _
  simp only [nativeMarkedContinuationWord, nativeMarkedMemoryWord, markedReconstructsLabel, hi, Option.elim_some,
    Option.isSome_some, Bool.true_or, if_true, nativeWordChannel_append, LinearMap.comp_apply, W]

end QSampVerif.HNTest.NativeLabel
