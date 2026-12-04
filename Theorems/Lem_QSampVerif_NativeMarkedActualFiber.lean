import Theorems.Lem_QSampVerif_NativeMarkedKeepCompilerFiber
import Theorems.Lem_QSampVerif_NativeMarkedKeepSupport
import Theorems.Lem_QSampVerif_NativeMarkedKeepLayout

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 8200

namespace QSampVerif.HNTest.NativeLabel.NativeMarkedKeepLayout

open QAlgorithms QAlgorithms.Complexity

/-- The actual local chart realizes the selected native branch once the
formatter writes its records into the otherwise initialized chart. -/
theorem circuit_occupied_fiber {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (ψ : QState (width n))
    (hReady : ∀ y, ψ y ≠ 0 → ∀ w, w ∉ Set.range (proverCore n) → w ∉ formatRecordWires n → y w = false)
    (x : Qubits (width n)) (hx : ψ x ≠ 0)
    (decoded : DefectSetting) (hDecodedMember : decoded ∈ defectDispatchSettings)
    (hDecoded : x ((defect n).record (.inl 0)) = true → ∀ q : (Fin 9 × Fin 3) ⊕ Fin 9,
      x ((defect n).record (.inr q)) = defectRecordBit decoded (.inr q))
    (φ : QState n) (hInput : ∀ z, ψ (Steane.replaceBits (defect n).data x z) = Steane.onRegister (regularTagInputWire n) φ z)
    (b : Bool) (selected : MarkedContinuationSetting) (hSelected : x ∘ (continuation n).record = selected.record)
    (label : Qubits 9) (z : Qubits (regularTagWidth n)) :
    let a := (kept n).reportedBasis x b
    runLayered (circuit B anchor) ψ (Steane.replaceBits (defect n).data (Steane.replaceBits (reentry n).answer a label) z) =
      runLayered (inverseNativeCircuit (nativeMarkedExtraction B anchor))
        (fun y => if y ∘ (retainedLabelLayout n).report = (fun _ => false) then
          reportSlice (retainedLabelLayout n) label
            (runLayered (selected.word n) (MarkedKeepLayout.signedBranch B anchor decoded (x ((defect n).record (.inl 0))) b φ)) y
          else 0) z := by
  intro a
  let K := kept n
  let C := continuation n
  let R := reentry n
  have hCD : C.data = K.defect.data := rfl
  have hRD : R.data = K.defect.data := rfl
  let before := K.circuit B anchor defectDispatchSettings []
  let reported := runLayered before ψ
  have hOutside (q : Fin (width n)) (hq : q ∉ Set.range K.defect.data) : q ∉ Set.range (proverCore n) :=
    fun ⟨j,hj⟩ => hq ⟨regularTagInputWire n j,hj⟩
  have hZero (y : Qubits (width n)) (hy : ψ y ≠ 0) (q : Fin (width n))
      (hq : q ∉ Set.range K.defect.data) (hf : q ∉ formatRecordWires n) : y q = false :=
    hReady y hy q (hOutside q hq) hf
  have hD (y : Qubits (width n)) (hy : (defect n).dirtySpace y) : ψ y = 0 := by
    by_contra hn
    have hScratch (j : Fin 42) : y ((defect n).scratch j) = false :=
      hZero y hn _ ((defect n).scratchOff j) (defectScratch_off_formatRecord n j)
    simp only [DefectRecordLayout.dirtySpace,hScratch,Bool.false_eq_true,false_or,exists_const] at hy
  have hCleanCurrent : ¬(defect n).dirtySpace x := fun hd => hx (hD x hd)
  have hOff (w : NativeMarkedOutcome.Wire) (hw : w ≠ .good) : outcome n w ∉ Set.range K.defect.data := K.outcomeOff w hw
  have hCounterBlank (y : Qubits (width n)) (hy : ψ y ≠ 0) : y K.history = false ∧
      y (K.outcome .failure) = false ∧ y (K.outcome .wrong) = false ∧
      y (K.outcome .abortNow) = false ∧ y (K.outcome .abortNext) = false :=
    ⟨hZero y hy _ K.historyOffData (history_off_formatRecord n),
      hZero y hy _ (hOff .failure (by decide)) (modifiedOutcome_off_formatRecord n _ (Or.inl rfl)),
      hZero y hy _ (hOff .wrong (by decide)) (modifiedOutcome_off_formatRecord n _ (Or.inr (Or.inl rfl))),
      hZero y hy _ (hOff .abortNow (by decide)) (modifiedOutcome_off_formatRecord n _ (Or.inr (Or.inr (Or.inl rfl)))),
      hZero y hy _ (hOff .abortNext (by decide)) (modifiedOutcome_off_formatRecord n _ (Or.inr (Or.inr (Or.inr rfl))))⟩
  have hProtected (y : Qubits (width n)) (hy : reported y ≠ 0) (q : Fin (width n))
      (hData : q ∉ Set.range K.defect.data) (hFormat : q ∉ formatRecordWires n)
      (hHist : q ≠ K.history) (hOutcome : ∀ w, q ≠ K.outcome w) : y q = false := by
    obtain ⟨u,hu,_,_,hSame,_⟩ := K.circuit_reported_occupied B anchor ψ hD hCounterBlank y hy
    rw [hSame q hData hHist (hOutcome _) (hOutcome _) (hOutcome _) (hOutcome _)]
    exact hZero u hu q hData hFormat
  have hCont (y : Qubits (width n)) (hy : C.dirtySpace y) : reported y = 0 := by
    by_contra hn
    have hScratch (j : Fin 59) : y (C.scratch j) = false :=
      hProtected y hn _ (C.scratchOff j) (continuationScratch_off_formatRecord n j)
        (continuationScratch_ne_history n j) (continuationScratch_ne_outcome n j)
    simp only [NativeWordDispatch.RecordLayout.dirtySpace,hScratch,Bool.false_eq_true,false_or,exists_const] at hy
  have hBasis (q : Fin (width n)) (hData : q ∉ Set.range K.defect.data) (hHist : q ≠ K.history)
      (hOutcome : ∀ w, q ≠ K.outcome w) : a q = x q :=
    K.reportedBasis_off x b q hData hHist (hOutcome _) (hOutcome _) (hOutcome _) (hOutcome _)
  have hContBasis (v : Qubits (regularTagWidth n)) : ¬C.dirtySpace (Steane.replaceBits K.defect.data a v) := by
    have hScratch (j : Fin 59) : Steane.replaceBits K.defect.data a v (C.scratch j) = false := by
      have hOff : C.scratch j ∉ Set.range K.defect.data := hCD ▸ C.scratchOff j
      rw [Steane.replaceBits_outside _ _ _ _ hOff,
        hBasis _ hOff (continuationScratch_ne_history n j) (continuationScratch_ne_outcome n j)]
      exact hZero x hx _ hOff (continuationScratch_off_formatRecord n j)
    simp only [NativeWordDispatch.RecordLayout.dirtySpace,hScratch,Bool.false_eq_true,false_or,exists_const,not_false_eq_true]
  have hRecord (v : Qubits (regularTagWidth n)) : Steane.replaceBits K.defect.data a v ∘ C.record = selected.record := by
    rw [← hSelected]
    funext q
    change Steane.replaceBits K.defect.data a v (C.record q) = x (C.record q)
    have hOff : C.record q ∉ Set.range K.defect.data := hCD ▸ C.recordOff q
    rw [Steane.replaceBits_outside _ _ _ _ hOff]
    exact hBasis _ hOff (continuationRecord_ne_history n q) (continuation_record_off_outcome n q)
  have hAnswer (y : Qubits (width n)) (hy : ∃ j, y (R.answer j) = true) : runLayered (before ++ C.circuit) ψ y = 0 := by
    by_contra hn
    obtain ⟨j,hj⟩ := hy
    rw [show runLayered (before ++ C.circuit) ψ = runLayered C.circuit reported from List.foldl_append ..] at hn
    obtain ⟨v,hv⟩ := C.circuit_occupied reported hCont y hn
    have hOff : R.answer j ∉ Set.range K.defect.data := hRD ▸ R.answerOff j
    have hOffC : R.answer j ∉ Set.range C.data := hCD.symm ▸ hOff
    have hz := hProtected _ hv (R.answer j) hOff (answer_off_formatRecord n j)
      (answer_ne_history n j) (answer_ne_outcome n j)
    rw [Steane.replaceBits_outside _ _ _ _ hOffC,hj] at hz
    cases hz
  have hFreshAnswer : a ∘ R.answer = fun _ => false := by
    funext j
    exact (hBasis _ (R.answerOff j) (answer_ne_history n j) (answer_ne_outcome n j)).trans
      (hZero x hx _ (R.answerOff j) (answer_off_formatRecord n j))
  exact nativeMarkedKeepCompiler_fiber K C R rfl rfl B anchor decoded hDecodedMember ψ hD
    (fun y h => by by_contra hn; exact Bool.false_ne_true ((hCounterBlank y hn).1.symm.trans h))
    x hCleanCurrent (hCounterBlank x hx).1 hDecoded φ hInput b selected label z hCont hContBasis hRecord hAnswer hFreshAnswer

/-- The selected native branch acts on a single current chart with
arbitrary earlier source history and spectators in the ambient state. -/
theorem placedCircuit_occupied_fiber {n m : ℕ} (e : Fin (width n) ↪ Fin m) (B : RoundStep n) (anchor : Fin 9)
    (ψ : QState m)
    (hReady : ∀ y, ψ y ≠ 0 → ∀ w, w ∉ Set.range (proverCore n) → w ∉ formatRecordWires n → y (e w) = false)
    (history : Qubits m) (x : Qubits (width n)) (hx : ψ (Steane.replaceBits e history x) ≠ 0)
    (decoded : DefectSetting) (hDecodedMember : decoded ∈ defectDispatchSettings)
    (hDecoded : x ((defect n).record (.inl 0)) = true → ∀ q : (Fin 9 × Fin 3) ⊕ Fin 9,
      x ((defect n).record (.inr q)) = defectRecordBit decoded (.inr q))
    (φ : QState n)
    (hInput : ∀ z, ψ (Steane.replaceBits ((defect n).data.trans e) (Steane.replaceBits e history x) z) =
      Steane.onRegister (regularTagInputWire n) φ z)
    (b : Bool) (selected : MarkedContinuationSetting) (hSelected : x ∘ (continuation n).record = selected.record)
    (label : Qubits 9) (z : Qubits (regularTagWidth n)) :
    let a := (kept n).reportedBasis x b
    let y := Steane.replaceBits (defect n).data (Steane.replaceBits (reentry n).answer a label) z
    runLayered (Steane.embedCircuit e (circuit B anchor)) ψ (Steane.replaceBits e history y) =
      runLayered (inverseNativeCircuit (nativeMarkedExtraction B anchor))
        (fun q => if q ∘ (retainedLabelLayout n).report = (fun _ => false) then
          reportSlice (retainedLabelLayout n) label
            (runLayered (selected.word n) (MarkedKeepLayout.signedBranch B anchor decoded (x ((defect n).record (.inl 0))) b φ)) q
          else 0) z := by
  intro a y
  let localState : QState (width n) := fun x => ψ (Steane.replaceBits e history x)
  have hReadyLocal (u : Qubits (width n)) (hu : localState u ≠ 0) (w : Fin (width n))
      (hCore : w ∉ Set.range (proverCore n)) (hRecord : w ∉ formatRecordWires n) : u w = false :=
    (Steane.replaceBits_inside e history u w).symm.trans (hReady _ hu w hCore hRecord)
  have hInputLocal (v : Qubits (regularTagWidth n)) :
      localState (Steane.replaceBits (defect n).data x v) = Steane.onRegister (regularTagInputWire n) φ v := by
    change ψ (Steane.replaceBits e history (Steane.replaceBits (defect n).data x v)) = _
    rw [Steane.replaceBits_nested]
    exact hInput v
  rw [Steane.runEmbedded_apply]
  have hStage (u : Qubits (width n)) : ψ (Steane.replaceBits e (Steane.replaceBits e history y) u) = localState u := by
    change ψ (Steane.replaceBits e (Steane.replaceBits e history y) u) = ψ (Steane.replaceBits e history u)
    apply congrArg ψ
    funext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨k,rfl⟩ := hj
      rw [Steane.replaceBits_inside,Steane.replaceBits_inside]
    · rw [Steane.replaceBits_outside _ _ _ _ hj,Steane.replaceBits_outside _ _ _ _ hj,Steane.replaceBits_outside _ _ _ _ hj]
  have hRead : Steane.replaceBits e history y ∘ e = y := funext (Steane.replaceBits_inside e history y)
  rw [funext hStage,hRead]
  exact circuit_occupied_fiber B anchor localState hReadyLocal x hx decoded hDecodedMember hDecoded φ hInputLocal b
    selected hSelected label z

end QSampVerif.HNTest.NativeLabel.NativeMarkedKeepLayout
