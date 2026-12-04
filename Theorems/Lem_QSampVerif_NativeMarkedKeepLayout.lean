import Theorems.Lem_QSampVerif_NativeMarkedKeepCompiler

set_option autoImplicit false
set_option maxRecDepth 3600
set_option maxHeartbeats 900000

namespace QSampVerif.HNTest.NativeLabel.NativeMarkedKeepLayout

open QAlgorithms QAlgorithms.Complexity NativeMarkedOutcome NativeFiniteChoice

/-- Ambient space for a single retained attempt. All private output records
occupy a fixed number of extra wires independent of the prover. -/
abbrev width (n : ℕ) : ℕ := regularTagWidth n + 209

private def slot (r off size : ℕ) (h : off + size ≤ 209) : Fin size ↪ Fin (r + 209) where
  toFun i := ⟨r + off + i.val, by have := i.isLt; omega⟩
  inj' := by
    intro i j he
    apply Fin.ext
    have hVal := congrArg Fin.val he
    exact Nat.add_left_cancel hVal

private def core (r : ℕ) : Fin r ↪ Fin (r + 209) := Fin.castLEEmb (by omega)

private theorem slot_ne_core (r off size : ℕ) (h : off + size ≤ 209) (i : Fin size) (j : Fin r) :
    slot r off size h i ≠ core r j := by
  intro he
  have hj := j.isLt
  have hVal := congrArg Fin.val he
  change r + off + i.val = j.val at hVal
  omega

private theorem slot_ne_slot (r a k b l : ℕ) (ha : a + k ≤ 209) (hb : b + l ≤ 209)
    (h : a + k ≤ b) (i : Fin k) (j : Fin l) : slot r a k ha i ≠ slot r b l hb j := by
  intro e
  have hi := i.isLt
  have hVal := congrArg Fin.val e
  change r + a + i.val = r + b + j.val at hVal
  omega

private def defectSlot (r : ℕ) : Fin 37 ↪ Fin (r + 209) := slot r 0 37 (by decide)
private def defectScratch (r : ℕ) : Fin 42 ↪ Fin (r + 209) := slot r 37 42 (by decide)
private def goodHistory (r : ℕ) : Fin (r + 209) := slot r 86 1 (by decide) 0
private def continuationRecord (r : ℕ) : Fin 54 ↪ Fin (r + 209) := slot r 87 54 (by decide)
private def continuationScratch (r : ℕ) : Fin 59 ↪ Fin (r + 209) := slot r 141 59 (by decide)
private def answerHistory (r : ℕ) : Fin 9 ↪ Fin (r + 209) := slot r 200 9 (by decide)

private def outcomePosition (r : ℕ) (mark : Fin r) : NativeMarkedOutcome.Wire → ℕ
  | .active => r
  | .good => mark.val
  | .expectedBad => r + 79
  | .missing => r + 80
  | .priorAbort => r + 81
  | .failure => r + 82
  | .wrong => r + 83
  | .abortNow => r + 84
  | .abortNext => r + 85

private def outcomeWire (r : ℕ) (mark : Fin r) (w : NativeMarkedOutcome.Wire) : Fin (r + 209) :=
  ⟨outcomePosition r mark w, by
    have hm := mark.isLt
    cases w <;> simp only [outcomePosition] <;> omega⟩

private theorem outcomeWire_injective (r : ℕ) (mark : Fin r) : Function.Injective (outcomeWire r mark) := by
  intro a b h
  have hVal : outcomePosition r mark a = outcomePosition r mark b := congrArg Fin.val h
  have hm := mark.isLt
  cases a <;> cases b <;> first | rfl | (simp only [outcomePosition] at hVal; omega)

private theorem outcomeWire_off_core (r : ℕ) (mark : Fin r) (w : NativeMarkedOutcome.Wire) (hw : w ≠ .good)
    (j : Fin r) : outcomeWire r mark w ≠ core r j := by
  intro h
  have hVal : outcomePosition r mark w = j.val := congrArg Fin.val h
  have hCore := j.isLt
  cases w <;> simp only [outcomePosition] at hVal <;> first | exact hw rfl | omega

private theorem history_off_outcome (r : ℕ) (mark : Fin r) (w : NativeMarkedOutcome.Wire) :
    goodHistory r ≠ outcomeWire r mark w := by
  intro h
  have hVal : r + 86 = outcomePosition r mark w := congrArg Fin.val h
  have hMark := mark.isLt
  cases w <;> simp only [outcomePosition] at hVal <;> omega

def defect (n : ℕ) : DefectRecordLayout n (width n) where
  data := core (regularTagWidth n)
  record := defectRecordIndex.symm.toEmbedding.trans (defectSlot (regularTagWidth n))
  scratch := defectScratch (regularTagWidth n)
  recordOff i := fun ⟨j, h⟩ => slot_ne_core _ 0 37 (by decide) (defectRecordIndex.symm i) j h.symm
  scratchOff i := fun ⟨j, h⟩ => slot_ne_core _ 37 42 (by decide) i j h.symm
  recordScratch i j := slot_ne_slot _ 0 37 37 42 (by decide) (by decide) (by decide) (defectRecordIndex.symm i) j

def outcome (n : ℕ) : NativeMarkedOutcome.Layout (width n) :=
  ⟨outcomeWire (regularTagWidth n) (retainedDefectWire n), outcomeWire_injective _ _⟩

private theorem modified_outcome_val_ge (n : ℕ) (w : NativeMarkedOutcome.Wire)
    (hw : w = .failure ∨ w = .wrong ∨ w = .abortNow ∨ w = .abortNext) :
    regularTagWidth n + 82 ≤ (outcome n w).val := by
  rcases hw with rfl | rfl | rfl | rfl
  · exact Nat.le_refl _
  · change regularTagWidth n + 82 ≤ regularTagWidth n + 83
    omega
  · change regularTagWidth n + 82 ≤ regularTagWidth n + 84
    omega
  · change regularTagWidth n + 82 ≤ regularTagWidth n + 85
    omega

private theorem defect_record_off_outcome (n : ℕ) (i : DefectRecordWire) (w : NativeMarkedOutcome.Wire)
    (hw : w = .failure ∨ w = .wrong ∨ w = .abortNow ∨ w = .abortNext) :
    (defect n).record i ≠ outcome n w := by
  intro h
  have hVal : regularTagWidth n + (defectRecordIndex.symm i).val = (outcome n w).val := congrArg Fin.val h
  have hi := (defectRecordIndex.symm i).isLt
  have hOff := modified_outcome_val_ge n w hw
  omega

private theorem defect_scratch_off_outcome (n : ℕ) (i : Fin 42) (w : NativeMarkedOutcome.Wire)
    (hw : w = .failure ∨ w = .wrong ∨ w = .abortNow ∨ w = .abortNext) :
    (defect n).scratch i ≠ outcome n w := by
  intro h
  have hVal : regularTagWidth n + 37 + i.val = (outcome n w).val := congrArg Fin.val h
  have hi := i.isLt
  have hOff := modified_outcome_val_ge n w hw
  omega

def kept (n : ℕ) : MarkedKeepLayout n (width n) where
  defect := defect n
  outcome := outcome n
  history := goodHistory (regularTagWidth n)
  outcomeGood := rfl
  outcomeOff w hw := fun ⟨j, h⟩ => outcomeWire_off_core _ _ w hw j h.symm
  historyOffData := fun ⟨j, h⟩ => slot_ne_core _ 86 1 (by decide) 0 j h.symm
  historyOffOutcome := history_off_outcome _ _
  historyOffRecord i := (slot_ne_slot _ 0 37 86 1 (by decide) (by decide) (by decide) (defectRecordIndex.symm i) 0).symm
  historyOffScratch i := (slot_ne_slot _ 37 42 86 1 (by decide) (by decide) (by decide) i 0).symm
  defectRecordKept x i := resultBasis_off_record _ x _ (defect_record_off_outcome n i _ (by decide))
    (defect_record_off_outcome n i _ (by decide)) (defect_record_off_outcome n i _ (by decide)) (defect_record_off_outcome n i _ (by decide))
  defectScratchKept x i := resultBasis_off_record _ x _ (defect_scratch_off_outcome n i _ (by decide))
    (defect_scratch_off_outcome n i _ (by decide)) (defect_scratch_off_outcome n i _ (by decide)) (defect_scratch_off_outcome n i _ (by decide))

theorem outcome_active (n : ℕ) : (outcome n) .active = (defect n).record (.inl 0) := rfl

def continuation (n : ℕ) : MarkedContinuationLayout n (width n) where
  data := core (regularTagWidth n)
  record := continuationRecord (regularTagWidth n)
  scratch := continuationScratch (regularTagWidth n)
  recordOff i := fun ⟨j, h⟩ => slot_ne_core _ 87 54 (by decide) i j h.symm
  scratchOff i := fun ⟨j, h⟩ => slot_ne_core _ 141 59 (by decide) i j h.symm
  recordScratch i j := slot_ne_slot _ 87 54 141 59 (by decide) (by decide) (by decide) i j

theorem defect_payload_off_outcome (n : ℕ) (q : (Fin 9 × Fin 3) ⊕ Fin 9) (w : NativeMarkedOutcome.Wire) :
    (defect n).record (.inr q) ≠ outcome n w := by
  intro h
  have hv : regularTagWidth n + (defectRecordIndex.symm (.inr q)).val =
      outcomePosition (regularTagWidth n) (retainedDefectWire n) w := congrArg Fin.val h
  cases w with
  | active =>
    have he := (defect n).record.injective (h.trans (outcome_active n))
    cases he
  | good => exact (defect n).recordOff (.inr q) ⟨retainedDefectWire n, h.symm⟩
  | expectedBad | missing | priorAbort | failure | wrong | abortNow | abortNext =>
    have hq := (defectRecordIndex.symm (.inr q)).isLt
    simp only [outcomePosition] at hv
    omega

theorem continuation_record_off_outcome (n : ℕ) (q : Fin 54) (w : NativeMarkedOutcome.Wire) :
    (continuation n).record q ≠ outcome n w := by
  intro h
  have hv := congrArg Fin.val h
  change regularTagWidth n + 87 + q.val = outcomePosition (regularTagWidth n) (retainedDefectWire n) w at hv
  have hGood := (retainedDefectWire n).isLt
  cases w <;> simp only [outcomePosition] at hv <;> omega

def reentry (n : ℕ) : MarkedReentryLayout n (width n) where
  data := core (regularTagWidth n)
  answer := answerHistory (regularTagWidth n)
  answerOff i := fun ⟨j, h⟩ => slot_ne_core _ 200 9 (by decide) i j h.symm

/-- The exact classes of local destinations used by source formatting. -/
def formatRecordWires (n : ℕ) : Set (Fin (width n)) :=
  Set.range (defect n).record ∪ Set.range (continuation n).record ∪
    {outcome n .expectedBad, outcome n .missing, outcome n .priorAbort}

private theorem formatRecordWires_indices {n : ℕ} {u : Fin (width n)} (h : u ∈ formatRecordWires n) :
    u.val < regularTagWidth n + 37 ∨
      regularTagWidth n + 79 ≤ u.val ∧ u.val < regularTagWidth n + 82 ∨
      regularTagWidth n + 87 ≤ u.val ∧ u.val < regularTagWidth n + 141 := by
  rcases h with (⟨j,rfl⟩ | ⟨j,rfl⟩) | (rfl | rfl | rfl)
  · left
    change regularTagWidth n + (defectRecordIndex.symm j).val < _
    exact Nat.add_lt_add_left (defectRecordIndex.symm j).isLt _
  · right; right
    change regularTagWidth n + 87 ≤ regularTagWidth n + 87 + j.val ∧
      regularTagWidth n + 87 + j.val < regularTagWidth n + 141
    omega
  · right; left
    change regularTagWidth n + 79 ≤ regularTagWidth n + 79 ∧ regularTagWidth n + 79 < regularTagWidth n + 82
    omega
  · right; left
    change regularTagWidth n + 79 ≤ regularTagWidth n + 80 ∧ regularTagWidth n + 80 < regularTagWidth n + 82
    omega
  · right; left
    change regularTagWidth n + 79 ≤ regularTagWidth n + 81 ∧ regularTagWidth n + 81 < regularTagWidth n + 82
    omega

theorem defectScratch_off_formatRecord (n : ℕ) (j : Fin 42) : (defect n).scratch j ∉ formatRecordWires n := by
  intro h
  have hi := formatRecordWires_indices h
  change regularTagWidth n + 37 + j.val < _ ∨
    _ ≤ regularTagWidth n + 37 + j.val ∧ regularTagWidth n + 37 + j.val < _ ∨
    _ ≤ regularTagWidth n + 37 + j.val ∧ regularTagWidth n + 37 + j.val < _ at hi
  omega

theorem continuationScratch_off_formatRecord (n : ℕ) (j : Fin 59) :
    (continuation n).scratch j ∉ formatRecordWires n := by
  intro h
  have hi := formatRecordWires_indices h
  change regularTagWidth n + 141 + j.val < _ ∨
    _ ≤ regularTagWidth n + 141 + j.val ∧ regularTagWidth n + 141 + j.val < _ ∨
    _ ≤ regularTagWidth n + 141 + j.val ∧ regularTagWidth n + 141 + j.val < _ at hi
  omega

theorem answer_off_formatRecord (n : ℕ) (j : Fin 9) : (reentry n).answer j ∉ formatRecordWires n := by
  intro h
  have hi := formatRecordWires_indices h
  change regularTagWidth n + 200 + j.val < _ ∨
    _ ≤ regularTagWidth n + 200 + j.val ∧ regularTagWidth n + 200 + j.val < _ ∨
    _ ≤ regularTagWidth n + 200 + j.val ∧ regularTagWidth n + 200 + j.val < _ at hi
  omega

theorem history_off_formatRecord (n : ℕ) : (kept n).history ∉ formatRecordWires n := by
  intro h
  have hi := formatRecordWires_indices h
  change regularTagWidth n + 86 < _ ∨ _ ≤ regularTagWidth n + 86 ∧ regularTagWidth n + 86 < _ ∨
    _ ≤ regularTagWidth n + 86 ∧ regularTagWidth n + 86 < _ at hi
  omega

theorem modifiedOutcome_off_formatRecord (n : ℕ) (w : NativeMarkedOutcome.Wire)
    (hw : w = .failure ∨ w = .wrong ∨ w = .abortNow ∨ w = .abortNext) : outcome n w ∉ formatRecordWires n := by
  intro h
  have hi := formatRecordWires_indices h
  have hlo := modified_outcome_val_ge n w hw
  have hhi : (outcome n w).val < regularTagWidth n + 86 := by
    rcases hw with rfl | rfl | rfl | rfl <;> change regularTagWidth n + _ < regularTagWidth n + 86 <;> omega
  omega

theorem continuationScratch_ne_history (n : ℕ) (j : Fin 59) : (continuation n).scratch j ≠ (kept n).history :=
  (slot_ne_slot _ 86 1 141 59 (by decide) (by decide) (by decide) 0 j).symm

theorem continuationRecord_ne_history (n : ℕ) (j : Fin 54) : (continuation n).record j ≠ (kept n).history :=
  (slot_ne_slot _ 86 1 87 54 (by decide) (by decide) (by decide) 0 j).symm

theorem answer_ne_history (n : ℕ) (j : Fin 9) : (reentry n).answer j ≠ (kept n).history :=
  (slot_ne_slot _ 86 1 200 9 (by decide) (by decide) (by decide) 0 j).symm

theorem continuationScratch_ne_outcome (n : ℕ) (j : Fin 59) (w : NativeMarkedOutcome.Wire) :
    (continuation n).scratch j ≠ outcome n w := by
  intro h
  have hv : regularTagWidth n + 141 + j.val = outcomePosition (regularTagWidth n) (retainedDefectWire n) w :=
    congrArg Fin.val h
  have hg := (retainedDefectWire n).isLt
  cases w <;> simp only [outcomePosition] at hv <;> omega

theorem answer_ne_outcome (n : ℕ) (j : Fin 9) (w : NativeMarkedOutcome.Wire) : (reentry n).answer j ≠ outcome n w := by
  intro h
  have hv : regularTagWidth n + 200 + j.val = outcomePosition (regularTagWidth n) (retainedDefectWire n) w :=
    congrArg Fin.val h
  have hg := (retainedDefectWire n).isLt
  cases w <;> simp only [outcomePosition] at hv <;> omega

def circuit {n : ℕ} (next : RoundStep n) (anchor : Fin 9) : Layered (width n) :=
  nativeMarkedKeepCompiler (kept n) (continuation n) (reentry n) next anchor

/-- Each attempt shares the original prover core and receives a distinct
326-wire bank for its chart, history, native selectors and cleaning ancillas. -/
abbrev arenaWidth (n rounds extra : ℕ) : ℕ := n + 326 * rounds + extra

def proverCore (n : ℕ) : Fin n ↪ Fin (width n) :=
  (regularTagInputWire n).trans (defect n).data

private def arenaIndex (n : ℕ) : Fin (width n) ≃ Fin n ⊕ Fin 326 :=
  let parts : Fin (width n) ≃ Fin ((58 + n) + 268) := finCongr (by
    unfold width
    rw [show regularTagWidth n = 58 + (n + 1) + 58 from width_count (n + 1) 58]
    omega)
  let left : Fin (58 + n) ≃ (Fin n ⊕ Fin 58) := finSumFinEquiv.symm.trans (Equiv.sumComm _ _)
  parts.trans (finSumFinEquiv.symm.trans ((Equiv.sumCongr left (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv))))

private theorem arenaIndex_core (n : ℕ) (j : Fin n) : arenaIndex n (proverCore n j) = .inl j := by
  have hCore : (arenaIndex n).symm (.inl j) = proverCore n j := by
    apply Fin.ext
    rfl
  rw [← hCore, Equiv.apply_symm_apply]

def arenaCore (n rounds extra : ℕ) : Fin n ↪ Fin (arenaWidth n rounds extra) :=
  Fin.castLEEmb (by unfold arenaWidth; omega)

private def arenaFresh (n rounds extra : ℕ) (i : Fin rounds) : Fin 326 ↪ Fin (arenaWidth n rounds extra) where
  toFun j := ⟨n + 326 * i.val + j.val, by
    have hi := i.isLt
    have hj := j.isLt
    unfold arenaWidth
    omega⟩
  inj' := by
    intro j k hj
    apply Fin.ext
    have hv := congrArg Fin.val hj
    exact Nat.add_left_cancel hv

private theorem arenaFresh_off_core (n rounds extra : ℕ) (i : Fin rounds) (j : Fin 326) (k : Fin n) :
    arenaFresh n rounds extra i j ≠ arenaCore n rounds extra k := by
  intro h
  have hv : n + 326 * i.val + j.val = k.val := congrArg Fin.val h
  have hk := k.isLt
  omega

def attemptPlacement (n rounds extra : ℕ) (i : Fin rounds) : Fin (width n) ↪ Fin (arenaWidth n rounds extra) :=
  (arenaIndex n).toEmbedding.trans
    ⟨Sum.elim (arenaCore n rounds extra) (arenaFresh n rounds extra i), by
      intro a b h
      cases a <;> cases b
      · exact congrArg Sum.inl ((arenaCore n rounds extra).injective h)
      · exact (arenaFresh_off_core n rounds extra i _ _ h.symm).elim
      · exact (arenaFresh_off_core n rounds extra i _ _ h).elim
      · exact congrArg Sum.inr ((arenaFresh n rounds extra i).injective h)⟩

theorem attemptPlacement_core (n rounds extra : ℕ) (i : Fin rounds) (j : Fin n) :
    attemptPlacement n rounds extra i (proverCore n j) = arenaCore n rounds extra j := by
  change Sum.elim _ _ (arenaIndex n (proverCore n j)) = _
  rw [arenaIndex_core]
  rfl

/-- Different attempts may share only the original prover coordinates. -/
theorem attemptPlacement_disjoint_ancillas (n rounds extra : ℕ) (i j : Fin rounds) (hij : i ≠ j)
    (a b : Fin (width n)) (ha : a ∉ Set.range (proverCore n)) (hb : b ∉ Set.range (proverCore n)) :
    attemptPlacement n rounds extra i a ≠ attemptPlacement n rounds extra j b := by
  have hAux (p : Fin (width n)) (hp : p ∉ Set.range (proverCore n)) : ∃ k, arenaIndex n p = .inr k := by
    cases h : arenaIndex n p with
    | inr k => exact ⟨k, rfl⟩
    | inl k => exact (hp ⟨k, (arenaIndex n).injective ((arenaIndex_core n k).trans h.symm)⟩).elim
  obtain ⟨u, hu⟩ := hAux a ha
  obtain ⟨v, hv⟩ := hAux b hb
  intro h
  change Sum.elim _ _ (arenaIndex n a) = Sum.elim _ _ (arenaIndex n b) at h
  rw [hu, hv] at h
  have hVal : n + 326 * i.val + u.val = n + 326 * j.val + v.val := congrArg Fin.val h
  have huLt := u.isLt
  have hvLt := v.isLt
  have hh : i.val ≠ j.val := fun h' => hij (Fin.ext h')
  omega

/-- The external message tape, raw report banks and bounded-stack programs
use this separate register after all per-attempt workspaces. -/
def arenaTail (n rounds extra : ℕ) : Fin extra ↪ Fin (arenaWidth n rounds extra) :=
  Fin.natAddEmb (n + 326 * rounds)

theorem arenaTail_off_attempt (n rounds extra : ℕ) (i : Fin rounds) (j : Fin extra) :
    arenaTail n rounds extra j ∉ Set.range (attemptPlacement n rounds extra i) := by
  rintro ⟨p, h⟩
  change Sum.elim _ _ (arenaIndex n p) = _ at h
  cases hp : arenaIndex n p with
  | inl q =>
    rw [hp] at h
    have hVal : q.val = n + 326 * rounds + j.val := congrArg Fin.val h
    have hq := q.isLt
    omega
  | inr q =>
    rw [hp] at h
    have hVal : n + 326 * i.val + q.val = n + 326 * rounds + j.val := congrArg Fin.val h
    have hi := i.isLt
    have hq := q.isLt
    omega

def placedCircuit {n rounds extra : ℕ} (i : Fin rounds) (B : RoundStep n) (anchor : Fin 9) :
    Layered (arenaWidth n rounds extra) :=
  Steane.embedCircuit (attemptPlacement n rounds extra i) (circuit B anchor)

end QSampVerif.HNTest.NativeLabel.NativeMarkedKeepLayout
