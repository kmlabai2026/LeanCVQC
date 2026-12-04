import Theorems.Lem_QSampVerif_NativeMarkedActualFiber
import Theorems.Lem_QSampVerif_NativeMarkedRuntimeReport
import Theorems.Lem_QSampVerif_NativeSourceArenaChart
import Theorems.Lem_QSampVerif_NativeSpectatorAmplitude

set_option autoImplicit false
set_option maxRecDepth 8900
set_option maxHeartbeats 2000000

namespace QSampVerif.HNTest.NativeLabel.NativeMarkedKeepLayout

open QAlgorithms QAlgorithms.Complexity

/-- The classical wires of one extracted branch, before the original
reserved second reply. -/
noncomputable def markedKeptRecord {n : ℕ} (x : Qubits (width n)) (b : Bool) (label : Qubits 9) : Qubits (width n) :=
  Steane.replaceBits (reentry n).answer ((kept n).reportedBasis x b) label

theorem markedKeptRecord_label {n : ℕ} (x : Qubits (width n)) (b : Bool) (label : Qubits 9) :
    markedKeptRecord x b label ∘ (reentry n).answer = label :=
  funext (Steane.replaceBits_inside _ _ _)

theorem markedKeptRecord_sign {n : ℕ} (x : Qubits (width n)) (b : Bool) (label : Qubits 9) :
    markedKeptRecord x b label (kept n).history = b := by
  unfold markedKeptRecord
  rw [Steane.replaceBits_outside _ _ _ _ (fun ⟨j,hj⟩ => answer_ne_history n j hj)]
  exact Function.update_self _ _ _

theorem markedKeptRecord_congr {n : ℕ} (x z : Qubits (width n)) (b : Bool) (label : Qubits 9)
    (hSame : ∀ w, w ∉ Set.range (defect n).data → x w = z w) (w : Fin (width n))
    (hw : w ∉ Set.range (defect n).data) : markedKeptRecord x b label w = markedKeptRecord z b label w := by
  unfold markedKeptRecord
  by_cases ha : w ∈ Set.range (reentry n).answer
  · obtain ⟨j,rfl⟩ := ha
    rw [Steane.replaceBits_inside,Steane.replaceBits_inside]
  · rw [Steane.replaceBits_outside _ _ _ _ ha,Steane.replaceBits_outside _ _ _ _ ha]
    exact (kept n).reportedBasis_congr_off_data x z b hSame w hw

/-- The occupied outputs have the exact counter and label record
outside the extraction chart. This includes every work coordinate. -/
theorem circuit_reported_occupied {n : ℕ} (B : RoundStep n) (anchor : Fin 9) (ψ : QState (width n))
    (hReady : ∀ x, ψ x ≠ 0 → ∀ w, w ∉ Set.range (proverCore n) → w ∉ formatRecordWires n → x w = false)
    (y : Qubits (width n)) (hy : runLayered (circuit B anchor) ψ y ≠ 0) :
    ∃ x, ψ x ≠ 0 ∧ ∀ w, w ∉ Set.range (defect n).data →
      y w = markedKeptRecord x (y (kept n).history) (y ∘ (reentry n).answer) w := by
  let K := kept n
  let C := continuation n
  let R := reentry n
  have hZero (x : Qubits (width n)) (hx : ψ x ≠ 0) (w : Fin (width n))
      (hData : w ∉ Set.range K.defect.data) (hFormat : w ∉ formatRecordWires n) : x w = false :=
    hReady x hx w (fun ⟨u,hu⟩ => hData ⟨regularTagInputWire n u,hu⟩) hFormat
  have hDirty (x : Qubits (width n)) (hd : K.defect.dirtySpace x) : ψ x = 0 := by
    by_contra hx
    have hs (j : Fin 42) : x (K.defect.scratch j) = false :=
      hZero x hx _ (K.defect.scratchOff j) (defectScratch_off_formatRecord n j)
    simp only [DefectRecordLayout.dirtySpace,hs,Bool.false_eq_true,false_or,exists_const] at hd
  have hBlank (x : Qubits (width n)) (hx : ψ x ≠ 0) : x K.history = false ∧
      x (K.outcome .failure) = false ∧ x (K.outcome .wrong) = false ∧
        x (K.outcome .abortNow) = false ∧ x (K.outcome .abortNext) = false :=
    ⟨hZero x hx K.history K.historyOffData (history_off_formatRecord n),
      hZero x hx (K.outcome .failure) (K.outcomeOff .failure (by decide)) (modifiedOutcome_off_formatRecord n _ (Or.inl rfl)),
      hZero x hx (K.outcome .wrong) (K.outcomeOff .wrong (by decide)) (modifiedOutcome_off_formatRecord n _ (Or.inr (Or.inl rfl))),
      hZero x hx (K.outcome .abortNow) (K.outcomeOff .abortNow (by decide))
        (modifiedOutcome_off_formatRecord n _ (Or.inr (Or.inr (Or.inl rfl)))),
      hZero x hx (K.outcome .abortNext) (K.outcomeOff .abortNext (by decide))
        (modifiedOutcome_off_formatRecord n _ (Or.inr (Or.inr (Or.inr rfl))))⟩
  obtain ⟨x,hx,_,_,_,hRecorded⟩ := nativeMarkedKeepCompiler_reported_occupied K C R rfl rfl
    (continuationScratch_ne_history n) (continuationScratch_ne_outcome n)
    (answer_ne_history n) (answer_ne_outcome n) B anchor ψ hDirty hBlank
    (fun x hx j => hZero x hx _ (C.scratchOff j) (continuationScratch_off_formatRecord n j)) y hy
  refine ⟨x,hx,fun w hw => ?_⟩
  by_cases ha : w ∈ Set.range R.answer
  · obtain ⟨u,rfl⟩ := ha
    exact (Steane.replaceBits_inside R.answer _ (y ∘ R.answer) u).symm
  · exact (hRecorded w hw ha).trans (Steane.replaceBits_outside R.answer _ _ _ ha).symm

/-- Resolving the sign and answer on the local extraction circuit gives
the exact reentered Kraus amplitude and the deterministic classical record. -/
theorem circuit_spectatorAmplitude {n : ℕ} (B : RoundStep n) (anchor : Fin 9) (x : Qubits (width n))
    (φ : QState n) (hReady : ∀ w, w ∉ Set.range (proverCore n) → w ∉ formatRecordWires n → x w = false)
    (hChart : ∀ j, j ∉ Set.range (regularTagInputWire n) → x ((defect n).data j) = false)
    (decoded : DefectSetting) (hDecoded : x ((defect n).record (.inl 0)) = true → ∀ q : (Fin 9 × Fin 3) ⊕ Fin 9,
      x ((defect n).record (.inr q)) = defectRecordBit decoded (.inr q))
    (selected : MarkedContinuationSetting) (hSelected : x ∘ (continuation n).record = selected.record)
    (y : Qubits (width n)) :
    let D := defect n
    let b := y (kept n).history
    let label := y ∘ (reentry n).answer
    let record := markedKeptRecord x b label
    runLayered (circuit B anchor) (Steane.spectatorAmplitude (proverCore n) x φ) y =
      if ∀ w, w ∉ Set.range D.data → y w = record w then
        nativeMarkedReentryBranch B anchor decoded (x (D.record (.inl 0))) b selected label φ (y ∘ D.data)
      else 0 := by
  intro D b label record
  classical
  let ψ := Steane.spectatorAmplitude (proverCore n) x φ
  have hFixed (u : Qubits (width n)) (hu : ψ u ≠ 0) (w : Fin (width n)) (hw : w ∉ Set.range (proverCore n)) :
      u w = x w := by
    by_contra h
    exact hu ((Steane.spectatorAmplitude_apply (proverCore n) x φ u).trans (if_neg (fun hs => h (hs w hw))))
  have hData (w : Fin (width n)) (hw : w ∉ Set.range D.data) : w ∉ Set.range (proverCore n) :=
    fun ⟨u,hu⟩ => hw ⟨regularTagInputWire n u,hu⟩
  have hPrepared (u : Qubits (width n)) (hu : ψ u ≠ 0) (w : Fin (width n)) (hw : w ∉ Set.range (proverCore n))
      (hf : w ∉ formatRecordWires n) : u w = false := (hFixed u hu w hw).trans (hReady w hw hf)
  by_cases hReport : ∀ w, w ∉ Set.range D.data → y w = record w
  · rw [if_pos hReport]
    by_cases hp : φ = 0
    · subst φ
      rw [Steane.spectatorAmplitude_zero,nativeMarkedReentryBranch_zero]
      exact congrFun (Steane.runLayered_zero _) y
    · obtain ⟨v,hv⟩ : ∃ v, φ v ≠ 0 := by
        by_contra h
        exact hp (funext (fun v => not_ne_iff.mp (fun hv => h ⟨v,hv⟩)))
      let a := Steane.replaceBits (proverCore n) x v
      have ha : ψ a ≠ 0 := by
        have hRead : a ∘ proverCore n = v := funext (Steane.replaceBits_inside _ _ _)
        have hSame (w : Fin (width n)) (hw : w ∉ Set.range (proverCore n)) : a w = x w := Steane.replaceBits_outside _ _ _ _ hw
        have hEval := (Steane.spectatorAmplitude_apply (proverCore n) x φ a).trans (if_pos hSame)
        exact fun h => hv ((hEval.trans (congrArg φ hRead)).symm.trans h)
      have hActive : a (D.record (.inl 0)) = x (D.record (.inl 0)) := hFixed a ha _ (hData _ (D.recordOff _))
      have hSetting (h : a (D.record (.inl 0)) = true) (q : (Fin 9 × Fin 3) ⊕ Fin 9) :
          a (D.record (.inr q)) = defectRecordBit decoded (.inr q) :=
        (hFixed a ha _ (hData _ (D.recordOff _))).trans (hDecoded (hActive.symm.trans h) q)
      have hWord : a ∘ (continuation n).record = selected.record :=
        (funext fun j => hFixed a ha _ (hData _ ((continuation n).recordOff j))).trans hSelected
      have hEmbed : Steane.spectatorAmplitude D.data x (Steane.onRegister (regularTagInputWire n) φ) = ψ :=
        Steane.spectatorAmplitude_onRegister (regularTagInputWire n) D.data x φ hChart
      have hInput (z : Qubits (regularTagWidth n)) :
          ψ (Steane.replaceBits D.data a z) = Steane.onRegister (regularTagInputWire n) φ z := by
        have hMatch (j : Fin (width n)) (hj : j ∉ Set.range D.data) : Steane.replaceBits D.data a z j = x j :=
          (Steane.replaceBits_outside _ _ _ _ hj).trans (hFixed a ha j (hData j hj))
        let input := Steane.onRegister (regularTagInputWire n) φ
        exact (congrFun hEmbed.symm _).trans
          ((Steane.spectatorAmplitude_apply D.data x input _).trans
            ((if_pos hMatch).trans (congrArg input (funext (Steane.replaceBits_inside _ _ _)))))
      have hY : Steane.replaceBits D.data (markedKeptRecord a b label) (y ∘ D.data) = y := by
        funext w
        by_cases hw : w ∈ Set.range D.data
        · obtain ⟨u,rfl⟩ := hw
          exact Steane.replaceBits_inside _ _ _ _
        · exact (Steane.replaceBits_outside _ _ _ _ hw).trans
            ((markedKeptRecord_congr a x b label (fun j hj => hFixed a ha j (hData j hj)) w hw).trans (hReport w hw).symm)
      have h := circuit_occupied_fiber B anchor ψ hPrepared a ha decoded (defectDispatchSettings_complete decoded)
        hSetting φ hInput b selected hWord label (y ∘ D.data)
      change runLayered (circuit B anchor) ψ (Steane.replaceBits D.data (markedKeptRecord a b label) (y ∘ D.data)) =
        nativeMarkedReentryBranch B anchor decoded (a (D.record (.inl 0))) b selected label φ (y ∘ D.data) at h
      rw [hY,hActive] at h
      exact h
  · rw [if_neg hReport]
    by_contra hy
    obtain ⟨u,hu,hs⟩ := circuit_reported_occupied B anchor ψ hPrepared y hy
    exact hReport (fun w hw => (hs w hw).trans
      (markedKeptRecord_congr u x b label (fun j hj => hFixed u hu j (hData j hj)) w hw))

/-- The literal placed extractor carries every earlier chart and
realizes the selected original branch on the enlarged live history. -/
theorem placedCircuit_spectatorAmplitude {n k rounds extra : ℕ} (i : Fin rounds) (B : RoundStep n) (anchor : Fin 9)
    (core : Fin n ↪ Fin k) (hMono : StrictMono core) (live : Fin k ↪ Fin (arenaWidth n rounds extra))
    (hCore : core.trans live = arenaCore n rounds extra) (used : Set (Fin rounds))
    (hLive : nativeArenaChartSupport live used) (hi : i ∉ used)
    (E : NativeArenaChartExtension core live ((defect n).data.trans (attemptPlacement n rounds extra i)))
    (x : Qubits (arenaWidth n rounds extra)) (φ : QState k) :
    let e := attemptPlacement n rounds extra i
    let a := x ∘ e
    let D := defect n
    (∀ w, w ∉ Set.range (proverCore n) → w ∉ formatRecordWires n → a w = false) →
    (∀ j, j ∉ Set.range (regularTagInputWire n) → a (D.data j) = false) →
    ∀ (decoded : DefectSetting), (a (D.record (.inl 0)) = true → ∀ q : (Fin 9 × Fin 3) ⊕ Fin 9,
      a (D.record (.inr q)) = defectRecordBit decoded (.inr q)) →
    ∀ (selected : MarkedContinuationSetting), a ∘ (continuation n).record = selected.record →
    ∀ y : Qubits (arenaWidth n rounds extra),
    let b := y (e (kept n).history)
    let label := y ∘ e ∘ (reentry n).answer
    let saved := Steane.replaceBits e x (markedKeptRecord a b label)
    runLayered (placedCircuit i B anchor) (Steane.spectatorAmplitude live x φ) y =
      Steane.spectatorAmplitude E.ambient saved
        (nativeMarkedReentryBranch (placeSourceRound core B) anchor decoded (a (D.record (.inl 0))) b selected label φ) y := by
  intro e a D hReady hChart decoded hDecoded selected hSelected y b label saved
  classical
  let q := y ∘ e
  let z := y ∘ E.ambient
  let T := retainedChartPlacement core
  let outer := ∀ j, j ∉ Set.range live → j ∉ Set.range e → y j = x j
  let agrees := ∀ w, w ∉ Set.range D.data → q w = markedKeptRecord a b label w
  let same := ∀ j, j ∉ Set.range E.ambient → y j = saved j
  have hShare : (proverCore n).trans e = core.trans live :=
    (Function.Embedding.ext (attemptPlacement_core n rounds extra i)).trans hCore.symm
  have hSlot (w : Fin (width n)) (hw : w ∉ Set.range (proverCore n)) : e w ∉ Set.range live := by
    by_cases hd : w ∈ Set.range D.data
    · obtain ⟨u,rfl⟩ := hd
      exact nativeArenaChartSupport_fresh hLive i hi u (fun ⟨v,hv⟩ => hw ⟨v,congrArg D.data hv⟩)
    · exact nativeArenaChartSupport_record hLive i w hd
  have hSame : same ↔ outer ∧ agrees := by
    constructor
    · intro h
      constructor
      · intro j hj he
        have hs : j ∉ Set.range E.ambient := fun hj' => ((E.covers j).mp hj').elim hj
          (fun ⟨u,hu⟩ => he ⟨D.data u,hu⟩)
        exact (h j hs).trans (Steane.replaceBits_outside e _ _ _ he)
      · intro w hw
        have hs : e w ∉ Set.range E.ambient := fun hj => ((E.covers _).mp hj).elim
          (nativeArenaChartSupport_record hLive i w hw) (fun ⟨u,hu⟩ => hw ⟨u,e.injective hu⟩)
        exact (h _ hs).trans (Steane.replaceBits_inside e _ _ w)
    · rintro ⟨hOuter,hReport⟩ j hj
      by_cases he : j ∈ Set.range e
      · obtain ⟨w,rfl⟩ := he
        have hw : w ∉ Set.range D.data := fun ⟨u,hu⟩ => hj ((E.covers _).mpr (Or.inr ⟨u,congrArg e hu⟩))
        exact (hReport w hw).trans (Steane.replaceBits_inside e _ _ w).symm
      · exact (hOuter j (fun hl => hj ((E.covers _).mpr (Or.inl hl))) he).trans (Steane.replaceBits_outside e _ _ _ he).symm
  have hCarried : z ∘ regularTagInputWire k = y ∘ live :=
    congrArg (fun F : Fin k ↪ Fin (arenaWidth n rounds extra) => y ∘ F) E.carried
  have hSelectedRead : z ∘ T = q ∘ D.data :=
    congrArg (fun F : Fin (regularTagWidth n) ↪ Fin (arenaWidth n rounds extra) => y ∘ F) E.selected
  let slice : QState n := fun v => φ (Steane.replaceBits core (y ∘ live) v)
  let state : QState (width n) := fun v => Steane.spectatorAmplitude live x φ (Steane.replaceBits e y v)
  have hState : state = if outer then Steane.spectatorAmplitude (proverCore n) a slice else 0 :=
    Steane.spectatorAmplitude_localFiber live e core (proverCore n) hShare hSlot x y φ
  have hPlaced : runLayered (placedCircuit i B anchor) (Steane.spectatorAmplitude live x φ) y =
      runLayered (circuit B anchor) state q := Steane.runEmbedded_apply e _ _ y
  let act := a (D.record (.inl 0))
  let result := nativeMarkedReentryBranch (placeSourceRound core B) anchor decoded act b selected label φ
  have hResult : result z = nativeMarkedReentryBranch B anchor decoded act b selected label slice (q ∘ D.data) := by
    have h := nativeMarkedReentryBranch_place core hMono B anchor decoded act b selected label φ z
    dsimp only at h
    exact h.trans (congrArg₂ (nativeMarkedReentryBranch B anchor decoded act b selected label)
      (funext fun v => congrArg φ (congrArg (fun a => Steane.replaceBits core a v) hCarried)) hSelectedRead)
  have hRhs : Steane.spectatorAmplitude E.ambient saved result y = (if outer ∧ agrees then result z else 0) :=
    (Steane.spectatorAmplitude_apply E.ambient saved result y).trans (if_congr hSame rfl rfl)
  refine hPlaced.trans (Eq.trans ?_ hRhs.symm)
  by_cases h : outer
  · have hUse := hState.trans (if_pos h)
    refine (congrArg (fun s => runLayered (circuit B anchor) s q) hUse).trans ?_
    have hLocal := circuit_spectatorAmplitude B anchor a slice hReady hChart decoded hDecoded selected hSelected q
    exact hLocal.trans (if_congr (and_iff_right h).symm hResult.symm rfl)
  · have hZero := hState.trans (if_neg h)
    exact (congrArg (fun s => runLayered (circuit B anchor) s q) hZero).trans
      ((congrFun (Steane.runLayered_zero _) q).trans (if_neg (fun h' => h h'.1)).symm)

/-- All signs and labels in the actual placed extraction have disjoint
classical records. Their coherent sum is the full extraction circuit. -/
theorem placedCircuit_spectatorAmplitude_sum {n k rounds extra : ℕ} (i : Fin rounds) (B : RoundStep n) (anchor : Fin 9)
    (core : Fin n ↪ Fin k) (hMono : StrictMono core) (live : Fin k ↪ Fin (arenaWidth n rounds extra))
    (hCore : core.trans live = arenaCore n rounds extra) (used : Set (Fin rounds))
    (hLive : nativeArenaChartSupport live used) (hi : i ∉ used)
    (E : NativeArenaChartExtension core live ((defect n).data.trans (attemptPlacement n rounds extra i)))
    (x : Qubits (arenaWidth n rounds extra)) (φ : QState k) :
    let e := attemptPlacement n rounds extra i
    let a := x ∘ e
    let D := defect n
    (∀ w, w ∉ Set.range (proverCore n) → w ∉ formatRecordWires n → a w = false) →
    (∀ j, j ∉ Set.range (regularTagInputWire n) → a (D.data j) = false) →
    ∀ (decoded : DefectSetting), (a (D.record (.inl 0)) = true → ∀ q : (Fin 9 × Fin 3) ⊕ Fin 9,
      a (D.record (.inr q)) = defectRecordBit decoded (.inr q)) →
    ∀ (selected : MarkedContinuationSetting), a ∘ (continuation n).record = selected.record →
    runLayered (placedCircuit i B anchor) (Steane.spectatorAmplitude live x φ) =
      ∑ p : Bool × Qubits 9,
        Steane.spectatorAmplitude E.ambient (Steane.replaceBits e x (markedKeptRecord a p.1 p.2))
          (nativeMarkedReentryBranch (placeSourceRound core B) anchor decoded (a (D.record (.inl 0))) p.1 selected p.2 φ) := by
  intro e a D hReady hChart decoded hDecoded selected hSelected
  classical
  let K := kept n
  let R := reentry n
  have hSupport := E.support hLive
  have hSignOff : e K.history ∉ Set.range E.ambient := nativeArenaChartSupport_record hSupport i _ K.historyOffData
  have hAnswerOff (j : Fin 9) : e (R.answer j) ∉ Set.range E.ambient := nativeArenaChartSupport_record hSupport i _ (R.answerOff j)
  funext y
  let measured := (y (e K.history), y ∘ e ∘ R.answer)
  rw [Finset.sum_apply, Finset.sum_eq_single measured]
  · exact placedCircuit_spectatorAmplitude i B anchor core hMono live hCore used hLive hi E x φ
      hReady hChart decoded hDecoded selected hSelected y
  · intro p _ hp
    rw [Steane.spectatorAmplitude_apply]
    apply if_neg
    intro hs
    have hS : y (e K.history) = p.1 :=
      (hs _ hSignOff).trans ((Steane.replaceBits_inside e _ _ _).trans (markedKeptRecord_sign a p.1 p.2))
    have hA : y ∘ e ∘ R.answer = p.2 := by
      funext j
      exact (hs _ (hAnswerOff j)).trans ((Steane.replaceBits_inside e _ _ _).trans
        (congrFun (markedKeptRecord_label a p.1 p.2) j))
    exact hp (Prod.ext hS.symm hA.symm)
  · simp

end QSampVerif.HNTest.NativeLabel.NativeMarkedKeepLayout
