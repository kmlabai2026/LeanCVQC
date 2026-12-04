import Theorems.Lem_QSampVerif_NativeMarkedKeepSupport
import Theorems.Lem_QSampVerif_RSPNativeMarkedFreshWork

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7700

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout

/-- Copying the selected label and running the inverse extractor leave
the counted failure and abort of the same native input branch readable. -/
theorem nativeMarkedKeepCompiler_reported_occupied {n m : ℕ} (K : MarkedKeepLayout n m)
    (C : MarkedContinuationLayout n m) (R : MarkedReentryLayout n m)
    (hC : C.data = K.defect.data) (hR : R.data = K.defect.data)
    (scratchHistory : ∀ j, C.scratch j ≠ K.history)
    (scratchOutcome : ∀ j w, C.scratch j ≠ K.outcome w)
    (answerHistory : ∀ j, R.answer j ≠ K.history)
    (answerOutcome : ∀ j w, R.answer j ≠ K.outcome w)
    (B : RoundStep n) (anchor : Fin 9) (ψ : QState m)
    (hDirty : ∀ x, K.defect.dirtySpace x → ψ x = 0)
    (hBlank : ∀ x, ψ x ≠ 0 → x K.history = false ∧ x (K.outcome .failure) = false ∧
      x (K.outcome .wrong) = false ∧ x (K.outcome .abortNow) = false ∧ x (K.outcome .abortNext) = false)
    (hScratch : ∀ x, ψ x ≠ 0 → ∀ j, x (C.scratch j) = false)
    (y : Qubits m) (hy : runLayered (nativeMarkedKeepCompiler K C R B anchor) ψ y ≠ 0) :
    ∃ x, ψ x ≠ 0 ∧
      y (K.outcome .failure) = (x (K.outcome .active) && !(y K.history)) ∧
      y (K.outcome .abortNext) = (x (K.outcome .priorAbort) ||
        ((x (K.outcome .active) && (y K.history == x (K.outcome .expectedBad))) || x (K.outcome .missing))) ∧
      (∀ j, j ∉ Set.range K.defect.data → j ∉ Set.range R.answer →
        j ≠ K.history → j ≠ K.outcome .failure → j ≠ K.outcome .wrong →
        j ≠ K.outcome .abortNow → j ≠ K.outcome .abortNext → y j = x j) ∧
      ∀ j, j ∉ Set.range K.defect.data → j ∉ Set.range R.answer → y j = K.reportedBasis x (y K.history) j := by
  let reported := runLayered (K.circuit B anchor defectDispatchSettings []) ψ
  have hOccupied (u : Qubits m) (hu : reported u ≠ 0) :=
    K.circuit_reported_occupied B anchor ψ hDirty hBlank u hu
  have hClean (u : Qubits m) (hu : C.dirtySpace u) : reported u = 0 := by
    by_contra hn
    obtain ⟨x,hx,_,_,hSame,_⟩ := hOccupied u hn
    have hZero (j : Fin 59) : u (C.scratch j) = false := by
      have hOff : C.scratch j ∉ Set.range K.defect.data := hC ▸ C.scratchOff j
      rw [hSame _ hOff (scratchHistory j) (scratchOutcome j .failure) (scratchOutcome j .wrong)
        (scratchOutcome j .abortNow) (scratchOutcome j .abortNext)]
      exact hScratch x hx j
    simp only [NativeWordDispatch.RecordLayout.dirtySpace,hZero,Bool.false_eq_true,false_or,exists_const] at hu
  rw [nativeMarkedKeepCompiler_run] at hy
  obtain ⟨z,hz,hRsame⟩ := R.circuit_occupied B anchor (runLayered C.circuit reported) y hy
  obtain ⟨data,hData⟩ := C.circuit_occupied reported hClean z hz
  let u := Steane.replaceBits C.data z data
  obtain ⟨x,hx,hFailure,hAbort,hEarlier,hCover⟩ := hOccupied u hData
  have hLater (j : Fin m) (hj : j ∉ Set.range K.defect.data) (hAnswer : j ∉ Set.range R.answer) : y j = u j :=
    (hRsame j (hR.symm ▸ hj) hAnswer).trans (Steane.replaceBits_outside _ _ _ _ (hC.symm ▸ hj)).symm
  have hSign := hLater K.history K.historyOffData (fun ⟨j,hj⟩ => answerHistory j hj)
  have hOut (w : NativeMarkedOutcome.Wire) (hw : w ≠ .good) : y (K.outcome w) = u (K.outcome w) :=
    hLater _ (K.outcomeOff w hw) (fun ⟨j,hj⟩ => answerOutcome j w hj)
  refine ⟨x,hx,?_,?_,(fun j hData hAnswer hH hF hW hN hA => ?_),?_⟩
  · rw [hOut .failure (by decide),hSign]
    exact hFailure
  · rw [hOut .abortNext (by decide),hSign]
    exact hAbort
  · exact (hLater j hData hAnswer).trans (hEarlier j hData hH hF hW hN hA)
  · intro j hj hAnswer
    rw [hSign]
    exact (hLater j hj hAnswer).trans (hCover j hj)

/-- The original reserved second reply preserves the copied extractor
report. Its failure and abort are read from the occupied formatted input. -/
theorem MarkedRuntimeAttempt.completeReported_occupied {n rounds extra : ℕ}
    (A : MarkedRuntimeAttempt n rounds extra) (i : Fin rounds) :
    let area := arenaWidth n rounds extra
    let e := attemptPlacement n rounds extra i
    let keptWord := placedCircuit (extra := extra) i A.second A.anchor
    let second := A.secondPorts.circuit rounds
    ∀ (ψ : QState area),
    (∀ x, ψ x ≠ 0 → ∀ w, w ∉ Set.range (proverCore n) → w ∉ formatRecordWires n → x (e w) = false) →
    ∀ (y : Qubits area), runLayered second (runLayered keptWord ψ) y ≠ 0 →
    ∃ x, ψ x ≠ 0 ∧
      y (e (outcome n .failure)) = (x (e (outcome n .active)) && !(y (e (kept n).history))) ∧
      y (e (outcome n .abortNext)) = (x (e (outcome n .priorAbort)) ||
        ((x (e (outcome n .active)) && (y (e (kept n).history) == x (e (outcome n .expectedBad)))) || x (e (outcome n .missing)))) ∧
      y (e (outcome n .expectedBad)) = x (e (outcome n .expectedBad)) ∧
      ∀ j, j ∉ Set.range e → j ∉ Set.range (A.secondPorts.placement rounds) → y j = x j := by
  intro area e keptWord second ψ hBlank y hy
  let reply := A.secondPorts.placement rounds
  obtain ⟨raw,hReach⟩ := embedded_occupied reply _ (runLayered keptWord ψ) y hy
  let z := Steane.replaceBits reply y raw
  let φ : QState (NativeMarkedKeepLayout.width n) := fun x => ψ (Steane.replaceBits e z x)
  have hLocalRun : runLayered (NativeMarkedKeepLayout.circuit A.second A.anchor) φ (z ∘ e) ≠ 0 := by
    change runLayered (Steane.embedCircuit e (NativeMarkedKeepLayout.circuit A.second A.anchor)) ψ z ≠ 0 at hReach
    rwa [Steane.runEmbedded_apply] at hReach
  have hOffCore (w : Fin (NativeMarkedKeepLayout.width n)) (hw : w ∉ Set.range (defect n).data) :
      w ∉ Set.range (proverCore n) := fun ⟨j,hj⟩ => hw ⟨regularTagInputWire n j,hj⟩
  have hLocal (x : Qubits (NativeMarkedKeepLayout.width n)) (hx : φ x ≠ 0)
      (w : Fin (NativeMarkedKeepLayout.width n)) (hData : w ∉ Set.range (defect n).data) (hw : w ∉ formatRecordWires n) :
      x w = false := (Steane.replaceBits_inside e z x w).symm.trans (hBlank _ hx w (hOffCore w hData) hw)
  have hD (x : Qubits (NativeMarkedKeepLayout.width n)) (hx : (defect n).dirtySpace x) : φ x = 0 := by
    by_contra hn
    have hZero (j : Fin 42) : x ((defect n).scratch j) = false :=
      hLocal x hn _ ((defect n).scratchOff j) (defectScratch_off_formatRecord n j)
    simp only [DefectRecordLayout.dirtySpace,hZero,Bool.false_eq_true,false_or,exists_const] at hx
  have hOffOutcome (w : NativeMarkedOutcome.Wire) (hw : w ≠ .good) : outcome n w ∉ Set.range (defect n).data :=
    (kept n).outcomeOff w hw
  have hH (x : Qubits (NativeMarkedKeepLayout.width n)) (hx : φ x ≠ 0) :
      x (kept n).history = false ∧ x (outcome n .failure) = false ∧ x (outcome n .wrong) = false ∧
      x (outcome n .abortNow) = false ∧ x (outcome n .abortNext) = false :=
    ⟨hLocal x hx _ (kept n).historyOffData (history_off_formatRecord n),
      hLocal x hx _ (hOffOutcome .failure (by decide)) (modifiedOutcome_off_formatRecord n _ (Or.inl rfl)),
      hLocal x hx _ (hOffOutcome .wrong (by decide)) (modifiedOutcome_off_formatRecord n _ (Or.inr (Or.inl rfl))),
      hLocal x hx _ (hOffOutcome .abortNow (by decide)) (modifiedOutcome_off_formatRecord n _ (Or.inr (Or.inr (Or.inl rfl)))),
      hLocal x hx _ (hOffOutcome .abortNext (by decide)) (modifiedOutcome_off_formatRecord n _ (Or.inr (Or.inr (Or.inr rfl))))⟩
  have hScratch (x : Qubits (NativeMarkedKeepLayout.width n)) (hx : φ x ≠ 0) (j : Fin 59) :
      x ((continuation n).scratch j) = false :=
    hLocal x hx _ ((continuation n).scratchOff j) (continuationScratch_off_formatRecord n j)
  obtain ⟨x,hx,hFailure,hAbort,hSame,_⟩ := nativeMarkedKeepCompiler_reported_occupied (kept n) (continuation n) (reentry n)
    rfl rfl (continuationScratch_ne_history n) (continuationScratch_ne_outcome n) (answer_ne_history n) (answer_ne_outcome n)
    A.second A.anchor φ hD hH hScratch (z ∘ e) hLocalRun
  let v := Steane.replaceBits e z x
  have hRead (w : Fin (NativeMarkedKeepLayout.width n)) : v (e w) = x w := Steane.replaceBits_inside e z x w
  have hPreserve (w : Fin (NativeMarkedKeepLayout.width n)) (hw : w ∉ Set.range (defect n).data) : y (e w) = z (e w) :=
    (Steane.replaceBits_outside _ _ _ _ (A.secondPorts.placement_off_aux i w (hOffCore w hw))).symm
  have hSign : y (e (kept n).history) = (z ∘ e) (kept n).history := hPreserve _ (kept n).historyOffData
  refine ⟨v,hx,?_,?_,?_,fun j hE hReply => ?_⟩
  · rw [hPreserve _ (hOffOutcome .failure (by decide)),hSign,hRead]
    exact hFailure
  · rw [hPreserve _ (hOffOutcome .abortNext (by decide)),hSign,hRead,hRead,hRead,hRead]
    exact hAbort
  · rw [hPreserve _ (hOffOutcome .expectedBad (by decide)),hRead]
    exact hSame _ (hOffOutcome .expectedBad (by decide)) (fun ⟨j,hj⟩ => answer_ne_outcome n j _ hj)
      ((kept n).historyOffOutcome _).symm ((outcome n).injective.ne (by decide))
      ((outcome n).injective.ne (by decide)) ((outcome n).injective.ne (by decide)) ((outcome n).injective.ne (by decide))
  · exact (Steane.replaceBits_outside _ _ _ _ hReply).symm.trans (Steane.replaceBits_outside _ _ _ _ hE).symm

end QSampVerif.HNTest.NativeLabel
