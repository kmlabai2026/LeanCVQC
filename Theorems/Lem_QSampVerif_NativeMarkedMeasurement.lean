import Theorems.Lem_QSampVerif_NativeRetainedDefectDispatch
import Theorems.Lem_QSampVerif_NativeMarkedOutcome

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativeMarkedOutcome

/-- The physical binary measurement deposits its result in the same wire
read by the reversible failure and abort record. -/
def markedMeasurementCircuit {n m : ℕ} (D : DefectRecordLayout n m) (R : NativeMarkedOutcome.Layout m)
    (settings : List DefectSetting) : Layered m :=
  D.circuit settings ++ NativeMarkedOutcome.circuit R

theorem markedMeasurementCircuit_valid {n m : ℕ} (D : DefectRecordLayout n m) (R : NativeMarkedOutcome.Layout m)
    (settings : List DefectSetting) : ∀ l ∈ markedMeasurementCircuit D R settings, LayerOk l := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact D.circuit_valid settings l h
  · exact NativeMarkedOutcome.circuit_valid R l h

/-- Report computation is an exact amplitude-preserving extension of the
literal G/B Kraus outcome, including the outcome which triggers abort. -/
theorem markedMeasurementCircuit_slice {n m : ℕ}
    (D : DefectRecordLayout n m) (R : NativeMarkedOutcome.Layout m)
    (settings : List DefectSetting) (hDistinct : settings.Nodup)
    (decoded : DefectSetting) (hDecodedMember : decoded ∈ settings)
    (ψ : QState m) (hψ : ∀ x, D.dirtySpace x → ψ x = 0) (x : Qubits m) (hx : ¬D.dirtySpace x)
    (hDecoded : x (D.record (.inl 0)) = true → ∀ i : (Fin 9 × Fin 3) ⊕ Fin 9,
      x (D.record (.inr i)) = defectRecordBit decoded (.inr i))
    (hClean : ∀ (y : Qubits (regularTagWidth n)) j,
      y (cleanWire (n + 1) regularTagCount j) = true → ψ (Steane.replaceBits D.data x y) = 0)
    (b : Bool) :
    let flag := retainedDefectWire n
    let y := x ∘ D.data
    let φ : QState (regularTagWidth n) := fun z => ψ (Steane.replaceBits D.data x z)
    runLayered (markedMeasurementCircuit D R settings) ψ
      (resultBasis R (Function.update x (D.data flag) b)) =
      if x (D.record (.inl 0)) then
        let good := applySiteEffects (retainedDefectLayout n decoded.2).rotation decoded.1 decoded.2 φ (List.finRange 9)
        (if b then good else φ - good) (Function.update y flag false)
      else if b then 0 else φ (Function.update y flag false) := by
  change runLayered (D.circuit settings ++ NativeMarkedOutcome.circuit R) ψ
    (resultBasis R (Function.update x (D.data (retainedDefectWire n)) b)) = _
  rw [show ∀ a c : Layered m, runLayered (a ++ c) ψ = runLayered c (runLayered a ψ)
    from fun _ _ => List.foldl_append .., NativeMarkedOutcome.circuit_apply]
  exact D.circuit_slice settings hDistinct decoded hDecodedMember ψ hψ x hx hDecoded hClean b

/-- Both new report bits have their literal meanings on the same basis
outcome that appears in `markedMeasurementCircuit_slice`. -/
theorem markedMeasurementCircuit_report {n m : ℕ} (D : DefectRecordLayout n m)
    (R : NativeMarkedOutcome.Layout m) (x : Qubits m) (b : Bool)
    (hGood : R .good = D.data (retainedDefectWire n))
    (hActive : R .active = D.record (.inl 0))
    (hFailure : x (R .failure) = false) (hWrong : x (R .wrong) = false)
    (hNow : x (R .abortNow) = false) (hNext : x (R .abortNext) = false) :
    let y := resultBasis R (Function.update x (D.data (retainedDefectWire n)) b)
    y (R .failure) = (x (D.record (.inl 0)) && !b) ∧
      y (R .abortNext) = (x (R .priorAbort) ||
        ((x (D.record (.inl 0)) && (b == x (R .expectedBad))) || x (R .missing))) := by
  let z := Function.update x (R .good) b
  have hKeep (w : NativeMarkedOutcome.Wire) (hw : w ≠ .good) : z (R w) = x (R w) :=
    Function.update_of_ne (R.injective.ne hw) b x
  have hB : z (R .good) = b := Function.update_self _ _ _
  have h := resultBasis_read R z
    ((hKeep .failure (by decide)).trans hFailure) ((hKeep .wrong (by decide)).trans hWrong)
    ((hKeep .abortNow (by decide)).trans hNow) ((hKeep .abortNext (by decide)).trans hNext)
  dsimp only at h ⊢
  rw [← hGood]
  rw [hB, hKeep .active (by decide), hKeep .priorAbort (by decide), hKeep .expectedBad (by decide),
    hKeep .missing (by decide), hActive] at h
  exact h

theorem markedMeasurementCircuit_numInstr_le {n m : ℕ} (D : DefectRecordLayout n m)
    (R : NativeMarkedOutcome.Layout m) (settings : List DefectSetting) :
    numInstr (markedMeasurementCircuit D R settings) ≤
      settings.length * 96066 * (2 * (2 + 35 * (126 * 38 + 92)) + 75) + 158 := by
  have hSize (a c : Layered m) : numInstr (a ++ c) = numInstr a + numInstr c := by simp [numInstr]
  rw [markedMeasurementCircuit, hSize, NativeMarkedOutcome.circuit_numInstr]
  exact Nat.add_le_add_right (D.circuit_numInstr_le settings) _

/-- The physical reported branch drives exactly the stopped counter
transition. The recorded failure bit is retained even on an aborting run. -/
theorem markedMeasurementCircuit_counter {n m rounds K d : ℕ} {F : Type*}
    (D : DefectRecordLayout n m) (R : NativeMarkedOutcome.Layout m)
    (x : Qubits m) (b : Bool) (old : SourceCounters rounds K d)
    (marked expectedBad : Bool) (family : Option F)
    (hGood : R .good = D.data (retainedDefectWire n))
    (hChosen : x (R .expectedBad) = expectedBad) (hAbort : x (R .priorAbort) = old.aborted)
    (hActive : x (R .active) = (match sourceSubstitution old.marks.val d marked family with
      | .paired _ => true
      | _ => false))
    (hMissing : x (R .missing) = (match sourceSubstitution old.marks.val d marked family with
      | .abort => true
      | _ => false))
    (hFailure : x (R .failure) = false) (hWrong : x (R .wrong) = false)
    (hNow : x (R .abortNow) = false) (hNext : x (R .abortNext) = false) :
    let report : SourceMarkedReport F := .keep marked family (!b) expectedBad
    let y := resultBasis R (Function.update x (D.data (retainedDefectWire n)) b)
    y (R .failure) = report.countedFailure old ∧ y (R .abortNext) = (report.advance old).aborted := by
  let z := Function.update x (R .good) b
  have hKeep (w : NativeMarkedOutcome.Wire) (hw : w ≠ .good) : z (R w) = x (R w) :=
    Function.update_of_ne (R.injective.ne hw) b x
  have hB : z (R .good) = !(!b) := by simp [z]
  dsimp only
  rw [← hGood]
  exact resultBasis_counter R z old marked (!b) expectedBad family hB
    ((hKeep .expectedBad (by decide)).trans hChosen) ((hKeep .priorAbort (by decide)).trans hAbort)
    ((hKeep .active (by decide)).trans hActive) ((hKeep .missing (by decide)).trans hMissing)
    ((hKeep .failure (by decide)).trans hFailure) ((hKeep .wrong (by decide)).trans hWrong)
    ((hKeep .abortNow (by decide)).trans hNow) ((hKeep .abortNext (by decide)).trans hNext)

end QSampVerif.HNTest.NativeLabel
