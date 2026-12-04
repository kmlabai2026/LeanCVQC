import Theorems.Lem_QSampVerif_NativeMarkedKeepCompiler

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7200

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity

theorem embedded_occupied {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) (ψ : QState m)
    (y : Qubits m) (hy : runLayered (Steane.embedCircuit e c) ψ y ≠ 0) :
    ∃ z : Qubits n, ψ (Steane.replaceBits e y z) ≠ 0 := by
  by_contra h
  push Not at h
  rw [Steane.runEmbedded_apply,show (fun z => ψ (Steane.replaceBits e y z)) = fun _ => 0 from funext h,
    Steane.runLayered_zero] at hy
  exact hy rfl

theorem MarkedContinuationLayout.circuit_occupied {n m : ℕ} (C : MarkedContinuationLayout n m)
    (ψ : QState m) (hClean : ∀ x, C.dirtySpace x → ψ x = 0)
    (y : Qubits m) (hy : runLayered C.circuit ψ y ≠ 0) :
    ∃ z : Qubits (regularTagWidth n), ψ (Steane.replaceBits C.data y z) ≠ 0 := by
  by_contra h
  push Not at h
  exact hy (NativeWordDispatch.circuit_support (C.dispatch MarkedContinuationSetting.record)
    markedContinuationSettings (fun t => (t.word n).flatten) C.dirtySpace
    (fun t _ x => C.dirtySpace_case t.record x) ψ hClean y (Or.inr h))

/-- Copying the reconstructed label and uncomputing the old chart
preserve all histories outside the chart and label registers. -/
theorem MarkedReentryLayout.circuit_occupied {n m : ℕ} (R : MarkedReentryLayout n m)
    (B : RoundStep n) (anchor : Fin 9) (ψ : QState m)
    (y : Qubits m) (hy : runLayered (R.circuit B anchor) ψ y ≠ 0) :
    ∃ x, ψ x ≠ 0 ∧ ∀ j, j ∉ Set.range R.data → j ∉ Set.range R.answer → y j = x j := by
  unfold MarkedReentryLayout.circuit at hy
  rw [show ∀ u v : Layered m, runLayered (u++v) ψ = runLayered v (runLayered u ψ) from
    fun _ _ => List.foldl_append ..] at hy
  obtain ⟨z,hz⟩ := embedded_occupied R.data _ (runLayered R.moveLabel ψ) y hy
  let u := Steane.replaceBits R.data y z
  have hu : runLayered R.moveLabel ψ u ≠ 0 := hz
  exact R.moveLabel_occupied ψ u hu |>.imp (fun x hx => ⟨hx.1,fun j hData hAnswer =>
    (Steane.replaceBits_outside _ _ _ _ hData).symm.trans (hx.2 j hData hAnswer)⟩)

/-- The actual extractor and its coherent counter word give the
failure and abort update of one occupied input history and copied sign. -/
theorem MarkedKeepLayout.circuit_reported_occupied {n m : ℕ} (K : MarkedKeepLayout n m)
    (B : RoundStep n) (anchor : Fin 9) (ψ : QState m)
    (hDirty : ∀ x, K.defect.dirtySpace x → ψ x = 0)
    (hBlank : ∀ x, ψ x ≠ 0 → x K.history = false ∧ x (K.outcome .failure) = false ∧
      x (K.outcome .wrong) = false ∧ x (K.outcome .abortNow) = false ∧ x (K.outcome .abortNext) = false)
    (y : Qubits m) (hy : runLayered (K.circuit B anchor defectDispatchSettings []) ψ y ≠ 0) :
    ∃ x, ψ x ≠ 0 ∧
      y (K.outcome .failure) = (x (K.outcome .active) && !(y K.history)) ∧
      y (K.outcome .abortNext) = (x (K.outcome .priorAbort) ||
        ((x (K.outcome .active) && (y K.history == x (K.outcome .expectedBad))) || x (K.outcome .missing))) ∧
      (∀ j, j ∉ Set.range K.defect.data → j ≠ K.history → j ≠ K.outcome .failure → j ≠ K.outcome .wrong →
        j ≠ K.outcome .abortNow → j ≠ K.outcome .abortNext → y j = x j) ∧
      ∀ j, j ∉ Set.range K.defect.data → y j = K.reportedBasis x (y K.history) j := by
  let extractor := Steane.embedCircuit K.defect.data (nativeMarkedExtraction B anchor)
  let initial := runLayered extractor ψ
  let signed := runLayered (K.defect.circuit defectDispatchSettings) initial
  have hClean (x : Qubits m) (hx : K.defect.dirtySpace x) : initial x = 0 := by
    by_contra hn
    obtain ⟨z,hz⟩ := embedded_occupied K.defect.data (nativeMarkedExtraction B anchor) ψ x hn
    have hScratch (j : Fin 42) : Steane.replaceBits K.defect.data x z (K.defect.scratch j) = x (K.defect.scratch j) :=
      Steane.replaceBits_outside _ _ _ _ (K.defect.scratchOff j)
    apply hz
    apply hDirty
    simpa only [DefectRecordLayout.dirtySpace,hScratch] using hx
  have hInitial (y : Qubits m) (hy : signed y ≠ 0) :
      ∃ x, ψ x ≠ 0 ∧ ∀ j, j ∉ Set.range K.defect.data → y j = x j := by
    obtain ⟨z,hz⟩ := K.defect.circuit_occupied defectDispatchSettings initial hClean y hy
    let a := Steane.replaceBits K.defect.data y z
    obtain ⟨u,hu⟩ := embedded_occupied K.defect.data (nativeMarkedExtraction B anchor) ψ a hz
    refine ⟨Steane.replaceBits K.defect.data a u,hu,fun j hj => ?_⟩
    rw [Steane.replaceBits_outside _ _ _ _ hj,show a j = y j from Steane.replaceBits_outside _ _ _ _ hj]
  have hSignedBlank (y : Qubits m) (hy : signed y ≠ 0) : y K.history = false ∧
      y (K.outcome .failure) = false ∧ y (K.outcome .wrong) = false ∧
      y (K.outcome .abortNow) = false ∧ y (K.outcome .abortNext) = false := by
    obtain ⟨x,hx,hSame⟩ := hInitial y hy
    rw [hSame _ K.historyOffData,hSame _ (K.outcomeOff .failure (by decide)),hSame _ (K.outcomeOff .wrong (by decide)),
      hSame _ (K.outcomeOff .abortNow (by decide)),hSame _ (K.outcomeOff .abortNext (by decide))]
    exact hBlank x hx
  have hRun : runLayered (NativeMarkedOutcome.circuit K.outcome ++
      releaseMarkedOutcome (K.defect.data (retainedDefectWire n)) K.history
        (fun h => K.historyOffData ⟨retainedDefectWire n,h⟩)) signed y ≠ 0 := by
    simpa only [signed,initial,extractor,MarkedKeepLayout.circuit,MarkedKeepLayout.marker_eq,markedMeasurementCircuit,
      Steane.embedCircuit,List.map_nil,List.append_nil,
      show ∀ (u v : Layered m) (φ : QState m), runLayered (u++v) φ = runLayered v (runLayered u φ) from
        fun _ _ _ => List.foldl_append ..] using hy
  obtain ⟨u,hu,hSign,hFailure,hAbort,hOut,hCover⟩ := K.releasedOutcome_occupied signed hSignedBlank y
    (by simpa only [K.marker_eq] using hRun)
  obtain ⟨x,hx,hSame⟩ := hInitial u hu
  have hA (w : NativeMarkedOutcome.Wire) (hw : w ≠ .good) : u (K.outcome w) = x (K.outcome w) :=
    hSame _ (K.outcomeOff w hw)
  refine ⟨x,hx,?_,?_,(fun j hData hH hF hW hN hA => ?_),?_⟩
  · rw [hSign,← hA .active (by decide)]
    exact hFailure
  · rw [hSign,← hA .priorAbort (by decide),← hA .active (by decide),← hA .expectedBad (by decide),← hA .missing (by decide)]
    exact hAbort
  · exact (hOut j (by rw [K.marker_eq]; exact fun h => hData ⟨retainedDefectWire n,h.symm⟩) hH hF hW hN hA).trans
      (hSame j hData)
  · intro j hj
    exact (hCover j hj).trans (K.reportedBasis_congr_off_data u x (y K.history) hSame j hj)

end QSampVerif.HNTest.NativeLabel
