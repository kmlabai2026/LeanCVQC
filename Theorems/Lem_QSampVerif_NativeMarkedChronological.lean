import Theorems.Lem_QSampVerif_NativeMarkedExtraction
import Theorems.Lem_QSampVerif_NativeMarkedContinuation

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativeMarkedOutcome
open scoped Matrix

/-- The measured outcome is saved before the reconstruction reuses the
chart's first report wire. The counter remains in separate persistent wires. -/
structure MarkedKeepLayout (n m : ℕ) where
  defect : DefectRecordLayout n m
  outcome : NativeMarkedOutcome.Layout m
  history : Fin m
  outcomeGood : outcome .good = defect.data (retainedDefectWire n)
  outcomeOff : ∀ w, w ≠ .good → outcome w ∉ Set.range defect.data
  historyOffData : history ∉ Set.range defect.data
  historyOffOutcome : ∀ w, history ≠ outcome w
  historyOffRecord : ∀ i, history ≠ defect.record i
  historyOffScratch : ∀ i, history ≠ defect.scratch i
  defectRecordKept : ∀ x i, resultBasis outcome x (defect.record i) = x (defect.record i)
  defectScratchKept : ∀ x i, resultBasis outcome x (defect.scratch i) = x (defect.scratch i)

namespace MarkedKeepLayout

private def marker {n m : ℕ} (L : MarkedKeepLayout n m) : Fin m :=
  L.defect.data (retainedDefectWire n)

theorem marker_eq {n m : ℕ} (L : MarkedKeepLayout n m) :
    L.marker = L.defect.data (retainedDefectWire n) := rfl

private theorem marker_ne_history {n m : ℕ} (L : MarkedKeepLayout n m) : L.marker ≠ L.history :=
  fun h => L.historyOffData ⟨_, h⟩

/-- Execute signed extraction, the binary measurement with private counters,
and the label/memory continuation in their physical order. -/
def circuit {n m : ℕ} (L : MarkedKeepLayout n m) (B : RoundStep n) (anchor : Fin 9)
    (settings : List DefectSetting) (continuation : Layered (regularTagWidth n)) : Layered m :=
  (Steane.embedCircuit L.defect.data (nativeMarkedExtraction B anchor) ++
    markedMeasurementCircuit L.defect L.outcome settings) ++
  releaseMarkedOutcome L.marker L.history L.marker_ne_history ++
  Steane.embedCircuit L.defect.data continuation

/-- This basis carries the old report and outcomes outside the chart. The
remaining chart coordinates can be overwritten by the next quantum word. -/
noncomputable def reportedBasis {n m : ℕ} (L : MarkedKeepLayout n m) (x : Qubits m) (b : Bool) : Qubits m :=
  Function.update (resultBasis L.outcome (Function.update x L.marker b)) L.history b

theorem reportedBasis_off {n m : ℕ} (L : MarkedKeepLayout n m) (x : Qubits m) (b : Bool) (j : Fin m)
    (hData : j ∉ Set.range L.defect.data) (hHistory : j ≠ L.history)
    (hFailure : j ≠ L.outcome .failure) (hWrong : j ≠ L.outcome .wrong)
    (hNow : j ≠ L.outcome .abortNow) (hNext : j ≠ L.outcome .abortNext) : L.reportedBasis x b j = x j := by
  rw [reportedBasis,Function.update_of_ne hHistory,resultBasis_off_record _ _ _ hFailure hWrong hNow hNext]
  exact Function.update_of_ne (fun h => hData ⟨retainedDefectWire n,h.symm⟩) b x

theorem reportedBasis_congr_off_data {n m : ℕ} (L : MarkedKeepLayout n m) (x y : Qubits m) (b : Bool)
    (hSame : ∀ j, j ∉ Set.range L.defect.data → x j = y j) (j : Fin m) (hData : j ∉ Set.range L.defect.data) :
    L.reportedBasis x b j = L.reportedBasis y b j := by
  let u := Function.update x L.marker b
  let v := Function.update y L.marker b
  have hOff (k : Fin m) (hk : k ∉ Set.range L.defect.data) : k ≠ L.marker :=
    fun he => hk ⟨retainedDefectWire n,he.symm⟩
  have hAgree (w : NativeMarkedOutcome.Wire) : u (L.outcome w) = v (L.outcome w) := by
    by_cases hw : w = .good
    · subst w
      have hGood : L.outcome .good = L.marker := L.outcomeGood
      simp only [u,v,hGood,Function.update_self]
    · have hk := L.outcomeOff w hw
      simp only [u,v,Function.update_of_ne (hOff _ hk),hSame _ hk]
  change Function.update (resultBasis L.outcome u) L.history b j =
    Function.update (resultBasis L.outcome v) L.history b j
  by_cases hHistory : j = L.history
  · rw [hHistory,Function.update_self,Function.update_self]
  · rw [Function.update_of_ne hHistory,Function.update_of_ne hHistory]
    by_cases hW : j ∈ Set.range (fun w => L.outcome w)
    · obtain ⟨w,rfl⟩ := hW
      exact resultBasis_agree L.outcome u v hAgree w
    · have hNo (w : NativeMarkedOutcome.Wire) : j ≠ L.outcome w := fun he => hW ⟨w,he.symm⟩
      rw [resultBasis_off_record _ _ _ (hNo _) (hNo _) (hNo _) (hNo _),
        resultBasis_off_record _ _ _ (hNo _) (hNo _) (hNo _) (hNo _)]
      simp only [u,v,Function.update_of_ne (hOff j hData),hSame j hData]

/-- The stored outcome, counted failure, and abort read together with the
continuation, even when reconstruction reuses the old outcome wire. -/
theorem reportedBasis_counter {n m rounds K d : ℕ} {F : Type*}
    (L : MarkedKeepLayout n m) (x : Qubits m) (b : Bool) (old : SourceCounters rounds K d)
    (marked expectedBad : Bool) (family : Option F)
    (hChosen : x (L.outcome .expectedBad) = expectedBad) (hAbort : x (L.outcome .priorAbort) = old.aborted)
    (hActive : x (L.outcome .active) = (match sourceSubstitution old.marks.val d marked family with
      | .paired _ => true
      | _ => false))
    (hMissing : x (L.outcome .missing) = (match sourceSubstitution old.marks.val d marked family with
      | .abort => true
      | _ => false))
    (hFailure : x (L.outcome .failure) = false) (hWrong : x (L.outcome .wrong) = false)
    (hNow : x (L.outcome .abortNow) = false) (hNext : x (L.outcome .abortNext) = false)
    (z : Qubits (regularTagWidth n)) :
    let report : SourceMarkedReport F := .keep marked family (!b) expectedBad
    let y := Steane.replaceBits L.defect.data (L.reportedBasis x b) z
    y L.history = b ∧ y (L.outcome .failure) = report.countedFailure old ∧
      y (L.outcome .abortNext) = (report.advance old).aborted := by
  have h := markedMeasurementCircuit_counter L.defect L.outcome x b old marked expectedBad family L.outcomeGood
    hChosen hAbort hActive hMissing hFailure hWrong hNow hNext
  dsimp only at h ⊢
  rw [Steane.replaceBits_outside _ _ _ _ L.historyOffData,
    Steane.replaceBits_outside _ _ _ _ (L.outcomeOff .failure (by decide)),
    Steane.replaceBits_outside _ _ _ _ (L.outcomeOff .abortNext (by decide))]
  simp only [reportedBasis, Function.update_self, Function.update_of_ne (L.historyOffOutcome .failure).symm,
    Function.update_of_ne (L.historyOffOutcome .abortNext).symm]
  exact ⟨True.intro, h⟩

noncomputable def signedBranch {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (active good : Bool) (φ : QState n) : QState (regularTagWidth n) :=
  let retained := retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ φ)
  let projected := applySiteEffects (retainedDefectLayout n decoded.2).rotation decoded.1 decoded.2 retained (List.finRange 9)
  fun z => if z (retainedDefectWire n) then 0 else
    if active then (if good then projected else retained - projected) z else if good then 0 else retained z

private theorem run_release {m : ℕ} (marker history : Fin m) (h : marker ≠ history)
    (ψ : QState m) (x : Qubits m) :
    runLayered (releaseMarkedOutcome marker history h) ψ x =
      ψ (Function.update (Function.update x marker (xor (x marker) (x history))) history (x marker)) := by
  change ψ (Function.update
    (Function.update x marker (xor (x marker) (x history))) history
    (xor ((Function.update x marker (xor (x marker) (x history))) history)
      ((Function.update x marker (xor (x marker) (x history))) marker))) = _
  simp only [Function.update_self, Function.update_of_ne h.symm]
  rw [Bool.xor_comm (x marker), ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

private theorem resultBasis_marker {n m : ℕ} (L : MarkedKeepLayout n m) (x : Qubits m) :
    resultBasis L.outcome x L.marker = x L.marker := by
  change resultBasis L.outcome x (L.defect.data (retainedDefectWire n)) = x (L.defect.data (retainedDefectWire n))
  rw [show L.defect.data (retainedDefectWire n) = L.outcome .good from L.outcomeGood.symm]
  exact resultBasis_off_record _ _ (L.outcome .good) (L.outcome.injective.ne (by decide))
    (L.outcome.injective.ne (by decide)) (L.outcome.injective.ne (by decide)) (L.outcome.injective.ne (by decide))

private theorem resultBasis_history {n m : ℕ} (L : MarkedKeepLayout n m) (x : Qubits m) :
    resultBasis L.outcome x L.history = x L.history :=
  resultBasis_off_record _ _ _ (L.historyOffOutcome _) (L.historyOffOutcome _)
    (L.historyOffOutcome _) (L.historyOffOutcome _)

/-- Each occupied reported basis state comes from one pre-counter
amplitude, so the copied sign, failure and absorbing abort agree. -/
theorem releasedOutcome_occupied {n m : ℕ} (L : MarkedKeepLayout n m) (ψ : QState m)
    (hBlank : ∀ x, ψ x ≠ 0 → x L.history = false ∧ x (L.outcome .failure) = false ∧
      x (L.outcome .wrong) = false ∧ x (L.outcome .abortNow) = false ∧ x (L.outcome .abortNext) = false)
    (y : Qubits m)
    (hy : runLayered (NativeMarkedOutcome.circuit L.outcome ++ releaseMarkedOutcome L.marker L.history L.marker_ne_history) ψ y ≠ 0) :
    ∃ x, ψ x ≠ 0 ∧ y L.history = x (L.outcome .good) ∧
      y (L.outcome .failure) = (x (L.outcome .active) && !(x (L.outcome .good))) ∧
      y (L.outcome .abortNext) = (x (L.outcome .priorAbort) ||
        ((x (L.outcome .active) && (x (L.outcome .good) == x (L.outcome .expectedBad))) || x (L.outcome .missing))) ∧
      (∀ j, j ≠ L.marker → j ≠ L.history → j ≠ L.outcome .failure → j ≠ L.outcome .wrong →
        j ≠ L.outcome .abortNow → j ≠ L.outcome .abortNext → y j = x j) ∧
      ∀ j, j ∉ Set.range L.defect.data → y j = L.reportedBasis x (y L.history) j := by
  let z := Function.update (Function.update y L.marker (xor (y L.marker) (y L.history))) L.history (y L.marker)
  obtain ⟨x,hBack⟩ := resultBasis_surjective L.outcome z
  have hx : ψ x ≠ 0 := by
    rw [show runLayered (NativeMarkedOutcome.circuit L.outcome ++
        releaseMarkedOutcome L.marker L.history L.marker_ne_history) ψ =
      runLayered (releaseMarkedOutcome L.marker L.history L.marker_ne_history)
        (runLayered (NativeMarkedOutcome.circuit L.outcome) ψ) from List.foldl_append ..,
      run_release] at hy
    change runLayered (NativeMarkedOutcome.circuit L.outcome) ψ z ≠ 0 at hy
    rwa [← hBack,NativeMarkedOutcome.circuit_apply] at hy
  obtain ⟨hHistory,hFailure,hWrong,hNow,hNext⟩ := hBlank x hx
  have hMarker : y L.marker = false := by
    calc
      y L.marker = z L.history := by simp only [z,Function.update_self]
      _ = x L.history := (congrFun hBack L.history).symm.trans (L.resultBasis_history x)
      _ = false := hHistory
  have hSign : y L.history = x (L.outcome .good) := by
    calc
      y L.history = z L.marker := by simp only [z,Function.update_of_ne L.marker_ne_history,Function.update_self,hMarker,Bool.false_xor]
      _ = x L.marker := (congrFun hBack L.marker).symm.trans (L.resultBasis_marker x)
      _ = x (L.outcome .good) := congrArg x L.outcomeGood.symm
  have hOutside (j : Fin m) (hMark : j ≠ L.marker) (hHist : j ≠ L.history) : z j = y j := by
    simp only [z,Function.update_of_ne hMark,Function.update_of_ne hHist]
  have hReport := resultBasis_read L.outcome x hFailure hWrong hNow hNext
  have hOff (w : NativeMarkedOutcome.Wire) (hw : w ≠ .good) : L.outcome w ≠ L.marker := by
    change L.outcome w ≠ L.defect.data (retainedDefectWire n)
    rw [← L.outcomeGood]
    exact L.outcome.injective.ne hw
  have hRead (w : NativeMarkedOutcome.Wire) (hw : w ≠ .good) : y (L.outcome w) = resultBasis L.outcome x (L.outcome w) :=
    (hOutside _ (hOff w hw) (L.historyOffOutcome w).symm).symm.trans (congrFun hBack _).symm
  refine ⟨x,hx,hSign,(hRead .failure (by decide)).trans hReport.1,(hRead .abortNext (by decide)).trans hReport.2,?_,?_⟩
  · intro j hM hH hF hW hN hA
    exact (hOutside j hM hH).symm.trans ((congrFun hBack j).symm.trans
      (resultBasis_off_record L.outcome x j hF hW hN hA))
  · intro j hData
    have hEq : x L.marker = y L.history := (congrArg x L.outcomeGood).symm.trans hSign.symm
    have hId : Function.update x L.marker (y L.history) = x := by rw [← hEq,Function.update_eq_self]
    rw [reportedBasis,hId]
    by_cases hH : j = L.history
    · rw [hH,Function.update_self]
    · rw [Function.update_of_ne hH]
      exact (hOutside j (fun he => hData ⟨retainedDefectWire n,he.symm⟩) hH).symm.trans (congrFun hBack j).symm

private theorem beforeRelease {n m : ℕ} (L : MarkedKeepLayout n m) (x : Qubits m) (b : Bool)
    (z : Qubits (regularTagWidth n)) (hz : z (retainedDefectWire n) = false) :
    let y := Steane.replaceBits L.defect.data (L.reportedBasis x b) z
    Function.update (Function.update y L.marker (xor (y L.marker) (y L.history))) L.history (y L.marker) =
      resultBasis L.outcome (Function.update (Steane.replaceBits L.defect.data
        (Function.update x L.history false) z) L.marker b) := by
  dsimp only
  let y := Steane.replaceBits L.defect.data (L.reportedBasis x b) z
  let u := Function.update (Steane.replaceBits L.defect.data (Function.update x L.history false) z) L.marker b
  let v := Function.update x L.marker b
  have hyMarker : y L.marker = false := (Steane.replaceBits_inside _ _ _ _).trans hz
  have hyHistory : y L.history = b :=
    (Steane.replaceBits_outside _ _ _ _ L.historyOffData).trans (Function.update_self _ _ _)
  change Function.update (Function.update y L.marker (xor (y L.marker) (y L.history))) L.history (y L.marker) = _
  rw [hyMarker, hyHistory, Bool.false_xor]
  have hAgree (w : NativeMarkedOutcome.Wire) : u (L.outcome w) = v (L.outcome w) := by
    by_cases hw : w = .good
    · subst w
      rw [L.outcomeGood]
      simp [u, v, marker]
    · have hwMarker : L.outcome w ≠ L.marker := fun h => L.outcomeOff w hw ⟨_, h.symm⟩
      simp only [u, v, Function.update_of_ne hwMarker,
        Steane.replaceBits_outside _ _ _ _ (L.outcomeOff w hw), Function.update_of_ne (L.historyOffOutcome w).symm]
  change Function.update (Function.update y L.marker b) L.history false = resultBasis L.outcome u
  funext j
  by_cases hjH : j = L.history
  · subst j
    simp only [Function.update_self, resultBasis_history, u, Function.update_of_ne L.marker_ne_history.symm,
      Steane.replaceBits_outside _ _ _ _ L.historyOffData]
  · rw [Function.update_of_ne hjH]
    by_cases hR : j ∈ Set.range L.outcome
    · obtain ⟨w, rfl⟩ := hR
      by_cases hw : w = .good
      · subst w
        rw [L.outcomeGood]
        change Function.update y L.marker b L.marker = resultBasis L.outcome u L.marker
        simp only [Function.update_self, resultBasis_marker, u]
      · have hwMarker : L.outcome w ≠ L.marker := fun h => L.outcomeOff w hw ⟨_, h.symm⟩
        rw [Function.update_of_ne hwMarker, resultBasis_agree _ _ _ hAgree w]
        dsimp only [y]
        simp only [Steane.replaceBits_outside _ _ _ _ (L.outcomeOff w hw), reportedBasis, Function.update_of_ne hjH, v]
    · have hjMarker : j ≠ L.marker := fun hh => hR ⟨.good, L.outcomeGood.trans hh.symm⟩
      have hOff (w : NativeMarkedOutcome.Wire) : j ≠ L.outcome w := fun h => hR ⟨w, h.symm⟩
      rw [Function.update_of_ne hjMarker, resultBasis_off_record _ _ _ (hOff _) (hOff _) (hOff _) (hOff _)]
      change y j = u j
      rw [show u j = Steane.replaceBits L.defect.data (Function.update x L.history false) z j from
        by simp only [u, Function.update_of_ne hjMarker]]
      by_cases hd : j ∈ Set.range L.defect.data
      · obtain ⟨i, rfl⟩ := hd
        exact (Steane.replaceBits_inside _ _ _ _).trans (Steane.replaceBits_inside _ _ _ _).symm
      · simp only [y, reportedBasis, Steane.replaceBits_outside _ _ _ _ hd, Function.update_of_ne hjH,
          resultBasis_off_record _ _ _ (hOff _) (hOff _) (hOff _) (hOff _), Function.update_of_ne hjMarker]

theorem applySiteEffects_zero {m : ℕ} (L : RotationLayout m) (axes : Fin 9 → Axis)
    (v : Qubits 9) (l : List (Fin 9)) : applySiteEffects L axes v 0 l = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [applySiteEffects, ih]
    funext x
    simp [siteMix, apply1]

theorem signedBranch_zero {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (active good : Bool) : signedBranch B anchor decoded active good (0 : QState n) = 0 := by
  funext z
  simp only [signedBranch,Matrix.mulVec_zero,map_zero,applySiteEffects_zero,Pi.zero_apply,sub_self,ite_self]

private theorem read_update_off {m : ℕ} (x : Qubits m) {j k : Fin m} (h : j ≠ k) (b : Bool) :
    Function.update x k b j = x j := Function.update_of_ne h b x

private theorem defectSpace_eq {n m : ℕ} (D : DefectRecordLayout n m) (x y : Qubits m)
    (h : ∀ i, x (D.scratch i) = y (D.scratch i)) : D.dirtySpace x ↔ D.dirtySpace y := by
  simp only [DefectRecordLayout.dirtySpace, h]

private theorem replace_again {n m : ℕ} (e : Fin n ↪ Fin m) (x : Qubits m) (y z : Qubits n) :
    Steane.replaceBits e (Steane.replaceBits e x y) z = Steane.replaceBits e x z := by
  funext j
  by_cases h : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := h
    rw [Steane.replaceBits_inside, Steane.replaceBits_inside]
  · simp only [Steane.replaceBits_outside _ _ _ _ h]

private theorem run_append {m : ℕ} (a b : Layered m) (ψ : QState m) :
    runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append ..

/-- On a complete output history fiber, the native kept-call instrument
runs the outer continuation on the literal signed Kraus amplitude. -/
theorem circuit_fiber {n m : ℕ} (L : MarkedKeepLayout n m) (B : RoundStep n) (anchor : Fin 9)
    (settings : List DefectSetting) (hDistinct : settings.Nodup)
    (decoded : DefectSetting) (hDecodedMember : decoded ∈ settings)
    (ψ : QState m) (hψ : ∀ x, L.defect.dirtySpace x → ψ x = 0)
    (hHistory : ∀ x, x L.history = true → ψ x = 0)
    (x : Qubits m) (hx : ¬L.defect.dirtySpace x) (hFresh : x L.history = false)
    (hDecoded : x (L.defect.record (.inl 0)) = true → ∀ i : (Fin 9 × Fin 3) ⊕ Fin 9,
      x (L.defect.record (.inr i)) = defectRecordBit decoded (.inr i))
    (φ : QState n) (hInput : ∀ z, ψ (Steane.replaceBits L.defect.data x z) = Steane.onRegister (regularTagInputWire n) φ z)
    (b : Bool) (continuation : Layered (regularTagWidth n)) (z : Qubits (regularTagWidth n)) :
    runLayered (L.circuit B anchor settings continuation) ψ (Steane.replaceBits L.defect.data (L.reportedBasis x b) z) =
      runLayered continuation (signedBranch B anchor decoded (x (L.defect.record (.inl 0))) b φ) z := by
  let D := L.defect
  let e := D.data
  let measured := Steane.embedCircuit e (nativeMarkedExtraction B anchor) ++ markedMeasurementCircuit D L.outcome settings
  let before := runLayered measured ψ
  let after := runLayered (releaseMarkedOutcome L.marker L.history L.marker_ne_history) before
  have hFiber (y : Qubits (regularTagWidth n)) :
      after (Steane.replaceBits e (L.reportedBasis x b) y) =
        signedBranch B anchor decoded (x (D.record (.inl 0))) b φ y := by
    let a := Steane.replaceBits e (L.reportedBasis x b) y
    let undo := Function.update (Function.update a L.marker (xor (a L.marker) (a L.history))) L.history (a L.marker)
    have haMarker : a L.marker = y (retainedDefectWire n) := Steane.replaceBits_inside _ _ _ _
    change runLayered (releaseMarkedOutcome L.marker L.history L.marker_ne_history) before a = _
    rw [run_release]
    change before undo = _
    cases hy : y (retainedDefectWire n)
    · have hReset : Function.update x L.history false = x := Function.update_eq_self_iff.mpr hFresh.symm
      rw [show undo = _ from L.beforeRelease x b y hy, hReset]
      let r := Steane.replaceBits e x y
      have hrScratch (i) : r (D.scratch i) = x (D.scratch i) :=
        Steane.replaceBits_outside _ _ _ _ (D.scratchOff i)
      have hrRecord (i) : r (D.record i) = x (D.record i) :=
        Steane.replaceBits_outside _ _ _ _ (D.recordOff i)
      have hrClean : ¬D.dirtySpace r := fun h => hx ((defectSpace_eq D r x hrScratch).mp h)
      have hrDecode : r (D.record (.inl 0)) = true → ∀ i, r (D.record (.inr i)) = defectRecordBit decoded (.inr i) := by
        simpa only [hrRecord] using hDecoded
      have hrInput (w : Qubits (regularTagWidth n)) :
          ψ (Steane.replaceBits e r w) = Steane.onRegister (regularTagInputWire n) φ w := by
        dsimp only [r]
        rw [replace_again]
        exact hInput w
      have hEval := nativeMarkedExtraction_measurement_slice B anchor D L.outcome settings hDistinct decoded hDecodedMember
        ψ hψ r hrClean hrDecode φ hrInput b
      have hrChart : r ∘ D.data = y := funext (fun i => Steane.replaceBits_inside _ _ _ i)
      have hRestore : Function.update y (retainedDefectWire n) false = y := Function.update_eq_self_iff.mpr hy.symm
      dsimp only at hEval
      rw [hrChart, hRestore] at hEval
      simpa only [before, measured, D, e, hrRecord, signedBranch, hy, Bool.false_eq_true, if_false,
        r, marker] using hEval
    · obtain ⟨u, hu⟩ := resultBasis_surjective L.outcome undo
      have huHistory : u L.history = true := by
        rw [← L.resultBasis_history u, hu]
        exact (Function.update_self _ _ _).trans (haMarker.trans hy)
      have huScratch (i) : u (D.scratch i) = x (D.scratch i) := by
        have hMarker : D.scratch i ≠ L.marker := fun h => D.scratchOff i ⟨_, h.symm⟩
        rw [← L.defectScratchKept u i, hu]
        change undo (D.scratch i) = _
        have hHist : D.scratch i ≠ L.history := (L.historyOffScratch i).symm
        dsimp only [undo]
        rw [read_update_off _ hHist, read_update_off _ hMarker]
        change Steane.replaceBits D.data (L.reportedBasis x b) y (D.scratch i) = _
        rw [Steane.replaceBits_outside _ _ _ _ (D.scratchOff i), reportedBasis, read_update_off _ hHist,
          L.defectScratchKept, read_update_off _ hMarker]
      have huRecord (i) : u (D.record i) = x (D.record i) := by
        have hMarker : D.record i ≠ L.marker := fun h => D.recordOff i ⟨_, h.symm⟩
        rw [← L.defectRecordKept u i, hu]
        change undo (D.record i) = _
        have hHist : D.record i ≠ L.history := (L.historyOffRecord i).symm
        dsimp only [undo]
        rw [read_update_off _ hHist, read_update_off _ hMarker]
        change Steane.replaceBits D.data (L.reportedBasis x b) y (D.record i) = _
        rw [Steane.replaceBits_outside _ _ _ _ (D.recordOff i), reportedBasis, read_update_off _ hHist,
          L.defectRecordKept, read_update_off _ hMarker]
      have huClean : ¬D.dirtySpace u := fun h => hx ((defectSpace_eq D u x huScratch).mp h)
      have huDecode : u (D.record (.inl 0)) = true → ∀ i, u (D.record (.inr i)) = defectRecordBit decoded (.inr i) := by
        simpa only [huRecord] using hDecoded
      have huInput (w : Qubits (regularTagWidth n)) :
          ψ (Steane.replaceBits e u w) = Steane.onRegister (regularTagInputWire n) 0 w := by
        rw [hHistory _ ((Steane.replaceBits_outside _ _ _ _ L.historyOffData).trans huHistory)]
        simp [Steane.onRegister]
      have hEval := nativeMarkedExtraction_measurement_slice B anchor D L.outcome settings hDistinct decoded hDecodedMember
        ψ hψ u huClean huDecode 0 huInput (u L.marker)
      rw [← hu]
      change before (resultBasis L.outcome u) = _
      have hBefore : before (resultBasis L.outcome u) = 0 := by
        simp only [Matrix.mulVec_zero, map_zero, applySiteEffects_zero, sub_zero] at hEval
        rw [show Function.update u (D.data (retainedDefectWire n)) (u L.marker) = u from
          Function.update_eq_self _ _] at hEval
        rw [show before (resultBasis L.outcome u) =
          runLayered (Steane.embedCircuit D.data (nativeMarkedExtraction B anchor) ++ markedMeasurementCircuit D L.outcome settings)
            ψ (resultBasis L.outcome u) from rfl, hEval]
        split <;> split <;> rfl
      simp only [hBefore, signedBranch, hy, if_true]
  change runLayered (measured ++ releaseMarkedOutcome L.marker L.history L.marker_ne_history ++
    Steane.embedCircuit e continuation) ψ (Steane.replaceBits e (L.reportedBasis x b) z) = _
  rw [run_append, run_append, Steane.runEmbedded_apply]
  rw [show Steane.replaceBits e (L.reportedBasis x b) z ∘ e = z from funext (fun i => Steane.replaceBits_inside _ _ _ i)]
  have hEq : (fun y => after (Steane.replaceBits e (Steane.replaceBits e (L.reportedBasis x b) z) y)) =
      signedBranch B anchor decoded (x (D.record (.inl 0))) b φ := by
    funext y
    rw [replace_again]
    exact hFiber y
  rw [hEq]

end MarkedKeepLayout

end QSampVerif.HNTest.NativeLabel
