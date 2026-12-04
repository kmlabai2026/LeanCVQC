import Theorems.Lem_QSampVerif_NativeSourceLabelDyad
import Theorems.Lem_QSampVerif_NativeSourceRetainedAdvice
import Theorems.Lem_QSampVerif_NativeSourceReconstructedPhaseAverage

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

/-- The raw branch sum is over the physical list of records, with no
dependence on a particular finite type enumeration. -/
theorem nativeSourceLabelAfterSecond_onRecords {n : ℕ} (k : ℕ) {R : Type*} (records : Finset R)
    (B : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (history : List NativeSourcePublicRecord)
    (record : R → NativeSourcePublicRecord) (ket : R → QState (regularTagWidth (nativeSourceWidth n k))) :
    nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k B anchor
      (∑ r ∈ records, Finsupp.single (history++[record r],ket r) 1)) =
      ∑ r ∈ records, ∑ raw : Qubits B.outW.length,
        let φ := nativeMarkedSecondLinear B anchor [] raw (ket r)
        Finsupp.single (nativeSourceLabels history++[(record r).2.2]) (Matrix.vecMulVec φ (star φ)) := by
  simp only [map_sum]
  exact Finset.sum_congr rfl fun r _ =>
    nativeSourceLabelAfterSecond_single k B anchor history (record r).1 (record r).2.1 (record r).2.2 (ket r)

/-- The independent raw first replies may carry arbitrary kets. Their
reserved second responses keep exactly the recorded verifier labels. -/
theorem nativeSourceLabelAfterSecond_sum {n : ℕ} (k : ℕ) {R : Type*} [Fintype R]
    (B : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (history : List NativeSourcePublicRecord)
    (record : R → NativeSourcePublicRecord) (ket : R → QState (regularTagWidth (nativeSourceWidth n k))) :
    nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k B anchor
      (∑ r, Finsupp.single (history++[record r],ket r) 1)) =
      ∑ r : R, ∑ raw : Qubits B.outW.length,
        let φ := nativeMarkedSecondLinear B anchor [] raw (ket r)
        Finsupp.single (nativeSourceLabels history++[(record r).2.2]) (Matrix.vecMulVec φ (star φ)) :=
  nativeSourceLabelAfterSecond_onRecords k Finset.univ B anchor history record ket

/-- Apply the reserved response to the actual record-indexed kets. -/
theorem NativeSourceReservedBranches.read_paths {n : ℕ} (k : ℕ) {R : Type*} (T : NativeSourceReservedBranches (nativeSourceWidth n k) R)
    (rows : Finset R) (B : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (history : List NativeSourcePublicRecord) :
    nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k B anchor (T.paths k rows history)) =
      T.density rows B anchor (nativeSourceLabels history) :=
  nativeSourceLabelAfterSecond_onRecords k rows B anchor history T.record T.state

/-- Resolve the complete two-round label density with a prescribed
output function. Equality is checked on individual kets. -/
theorem nativeSourceLabelAfterSecond_recordsOutput {n : ℕ} (k : ℕ) {R : Type*} (records : Finset R)
    (B : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (history : List NativeSourcePublicRecord)
    (record : R → NativeSourcePublicRecord) (ket : R → QState (regularTagWidth (nativeSourceWidth n k)))
    (label : R → Qubits 9) (output : R → Qubits B.outW.length → QState (regularTagWidth (nativeSourceWidth n k)))
    (hLabel : ∀ r, (record r).2.2 = label r)
    (hKet : ∀ r b, nativeMarkedSecondLinear B anchor [] b (ket r) = output r b) :
    nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k B anchor
      (∑ r ∈ records, Finsupp.single (history++[record r],ket r) 1)) =
      ∑ r ∈ records, ∑ b : Qubits B.outW.length,
        nativeSourceLabelDyad (n := n) (k+1) (nativeSourceLabels history++[label r]) (output r b) := by
  rw [nativeSourceLabelAfterSecond_onRecords k records B anchor history record ket]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => ?_
  rw [nativeSourceLabelDyad,← hLabel r,← hKet r b]

/-- Resolve all original records of a complete two-round call. -/
theorem nativeSourceLabelAfterSecond_output {n : ℕ} (k : ℕ) {R : Type*} [Fintype R]
    (B : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (history : List NativeSourcePublicRecord)
    (record : R → NativeSourcePublicRecord) (ket : R → QState (regularTagWidth (nativeSourceWidth n k)))
    (label : R → Qubits 9) (output : R → Qubits B.outW.length → QState (regularTagWidth (nativeSourceWidth n k)))
    (hLabel : ∀ r, (record r).2.2 = label r)
    (hKet : ∀ r b, nativeMarkedSecondLinear B anchor [] b (ket r) = output r b) :
    nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k B anchor
      (∑ r, Finsupp.single (history++[record r],ket r) 1)) =
      ∑ r : R, ∑ b : Qubits B.outW.length,
        nativeSourceLabelDyad (n := n) (k+1) (nativeSourceLabels history++[label r]) (output r b) :=
  nativeSourceLabelAfterSecond_recordsOutput k Finset.univ B anchor history record ket label output hLabel hKet

/-- The raw outcome sum of a source call can be conditioned on its
original cipher coins and converted pointwise to the normalized
physical dyad supplied by the complete native call. -/
theorem nativeSourceLabelCipherMix {n m : ℕ} (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (labels : List (Qubits 9)) (w : ℝ)
    (original : SourceRecord S κ L first → Qubits 9 → Qubits next.outW.length → QState m)
    (normalized : RSPAttemptCipherCoins S κ L → Qubits first.outW.length × Qubits 9 × Qubits next.outW.length → QState m)
    (h : ∀ a r, let φ := original (a.1,a.2,r.1) r.2.1 r.2.2
      Matrix.vecMulVec φ (star φ) = w • Matrix.vecMulVec (normalized a r) (star (normalized a r))) :
    (∑ x : SourceRecord S κ L first, ∑ v : Qubits 9, ∑ raw : Qubits next.outW.length,
      let φ := original x v raw
      Finsupp.single (labels++[v]) (Matrix.vecMulVec φ (star φ))) =
      ∑ a : RSPAttemptCipherCoins S κ L, w •
        ∑ r : Qubits first.outW.length × Qubits 9 × Qubits next.outW.length,
          let φ := normalized a r
          Finsupp.single (labels++[r.2.1]) (Matrix.vecMulVec φ (star φ)) := by
  rw [nativeSourceCipherTripleSum S κ L first next (fun x v raw =>
    Finsupp.single (labels++[v]) (Matrix.vecMulVec (original x v raw) (star (original x v raw))))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  let insert : Matrix (Qubits m) (Qubits m) ℂ →ₗ[ℝ] (List (Qubits 9) →₀ Matrix (Qubits m) (Qubits m) ℂ) :=
    Finsupp.lsingle (labels++[r.2.1])
  exact (congrArg insert (h a r)).trans (map_smul insert _ _)

end QSampVerif.HNTest.NativeLabel
