import Theorems.Lem_QSampVerif_RSPTagTablePredicate
import Theorems.Lem_QSampVerif_RSPRetainedRows

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms.Complexity
open HonestSourceEval NativeMeasurement

/-- Serialize the eight private tag labels for a single retained bank. -/
def tagBankRecord (record : RSPRetainedPreparation) : Str :=
  tup ([] :: List.ofFn (fun port : Fin 8 => rspTagLabelCode (record.axes port.succ, record.label port.succ)))

private theorem chronologicalTagTable (r : ℕ) [NeZero r] (log : RSPAttemptLog)
    (hSize : log.retained.length = r*r) :
    tup (log.retained.reverse.map tagBankRecord) = rspTagPrivateTable r (rspTagPrivateLabel r log) := by
  unfold rspTagPrivateTable
  apply congrArg tup
  apply List.ext_getElem
  · simp only [List.length_map,List.length_reverse,List.length_ofFn,hSize]
  · intro i hi hj
    have hIndex : i < log.retained.reverse.length := by simpa only [List.length_map] using hi
    have hVertex : i < r*r := by simpa only [List.length_reverse,hSize] using hIndex
    let vertex := (rspTagVertexOrder r).symm ⟨i,hVertex⟩
    let record := log.retained.reverse[i]'hIndex
    rw [List.getElem_map,List.getElem_ofFn]
    change tagBankRecord record = tup ([] :: List.ofFn (fun j => rspTagLabelCode (rspTagPrivateLabel r log (vertex,j))))
    have hPort (j : Fin 8) : rspTagPrivateLabel r log (vertex,j) = (record.axes j.succ,record.label j.succ) := by
      unfold rspTagPrivateLabel
      rw [← rspTagVertexOrder_index r vertex, show rspTagVertexOrder r vertex = ⟨i,hVertex⟩ from Equiv.apply_symm_apply _ _]
      dsimp only
      rw [List.getElem?_eq_getElem hIndex]
    simp only [tagBankRecord,hPort]

/-- Serialize the private tag rows in original chronological order. -/
def rspLoggedTagRows (log : RSPAttemptLog) : List Str :=
  log.retained.reverse.map tagBankRecord

theorem rspLoggedTagRows_eq_table (r : ℕ) [NeZero r] (log : RSPAttemptLog)
    (hSize : log.retained.length = r*r) :
    tup (rspLoggedTagRows log) = rspTagPrivateTable r (rspTagPrivateLabel r log) :=
  chronologicalTagTable r log hSize

/-- Reconstruct the private full tag table directly from the original
clipped view and the tape-selected attempts, in chronological vertex order. -/
theorem rspVerifierTagTable_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (input : Str) (tr : List (Str × Str))
        (C₀ d κ L bits r : ℕ) [NeZero r] (modes : List RSPComputationMode) (tape code : Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length → modes.length = r*r →
        let raw := tr.map fun p => p.2.take (V.msgBound input)
        let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) tape raw
        r*r ≤ log.retained.length →
        f (rspVerifierCounterInput C₀ d κ L bits (tr.length/2) modes tape code (V.view input tape tr)) =
          rspTagPrivateTable r (rspTagPrivateLabel r log) := by
  obtain ⟨f,hf,hs⟩ := rspVerifierRetainedRows_polytime hS tagBankRecord (rspIndexedTagBank_polytime hS)
  refine ⟨f,hf,?_⟩
  intro V input tr C₀ d κ L bits r hz modes tape code hC hd hdK hGrid raw log hAdequate
  have hEnough : modes.length ≤ log.retained.length := hGrid.le.trans hAdequate
  have hUpper : log.retained.length ≤ modes.length := by
    unfold log
    rw [rspVerifierPrefixLog_eq_indexed]
    simp only [rspIndexedLog,List.length_reverse,List.length_map,rspKeptIndices_count]
    exact Nat.min_le_left _ _
  have hSize : log.retained.length = r*r := le_antisymm (hUpper.trans hGrid.le) hAdequate
  calc
    _ = tup (log.retained.reverse.map tagBankRecord) := hs V input tr C₀ d κ L bits modes tape code hC hd hdK hEnough
    _ = _ := chronologicalTagTable r log hSize

end QSampVerif.HNTest
