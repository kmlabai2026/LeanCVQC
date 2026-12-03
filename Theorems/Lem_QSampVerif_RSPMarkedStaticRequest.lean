import Theorems.Lem_QSampVerif_RSPNativeMarkedMessageProgram
import Theorems.Lem_QSampVerif_SourceMarkedTerminal
import Theorems.Lem_QSampVerif_RSPNativeMarkedCounter

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- All marks and defect families can be sampled before any interaction.
Only the next retained slot is used by the current request. -/
structure RSPMarkedTape (K : ℕ) where
  marks : Fin K → Bool
  families : Fin K → Option SourceDefectFamily

def RSPMarkedTape.familyAt {K : ℕ} (tape : RSPMarkedTape K) (kept : ℕ) : Option SourceDefectFamily :=
  if h : kept < K then tape.families ⟨kept, h⟩ else none

def RSPMarkedTape.substitution {K : ℕ} (tape : RSPMarkedTape K) (d kept : ℕ) :
    SourceSubstitution SourceDefectFamily :=
  if kept < K then
    sourceSubstitution (SourceCounters.tapeCount tape.marks kept) d
      (SourceCounters.nextTapeMark tape.marks kept) (tape.familyAt kept)
  else .real

/-- The online kept-prefix summary and the static tape agree on every
successive choice of real, ideal, paired, or empty-family behavior. -/
theorem RSPMarkedTape.substitution_online {round K d : ℕ} (tape : RSPMarkedTape K)
    (old : SourceCounters round K d) (kept : ℕ) (hKept : kept = min K old.keeps.val)
    (hMark : old.marks.val = SourceCounters.tapeCount tape.marks old.keeps.val) :
    tape.substitution d kept =
      if h : old.keeps.val < K then
        sourceSubstitution old.marks.val d (tape.marks ⟨old.keeps.val, h⟩)
          (tape.families ⟨old.keeps.val, h⟩)
      else .real := by
  by_cases h : old.keeps.val < K
  · have he : kept = old.keeps.val := hKept.trans (min_eq_right h.le)
    rw [he]
    simp [RSPMarkedTape.substitution, RSPMarkedTape.familyAt, SourceCounters.nextTapeMark, h, hMark]
  · have he : kept = K := hKept.trans (min_eq_left (Nat.le_of_not_gt h))
    rw [he]
    simp [RSPMarkedTape.substitution, h]

def rspIndexedMarkedKept {S : QFHEScheme} {κ L bits : ℕ} (C₀ K d : ℕ)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (i : ℕ) : ℕ :=
  (rspKeptIndices (rspIndexedChoice C₀ K d coins) K i).length

def rspIndexedMarkedMessage (S : QFHEScheme) (κ L bits C₀ d round : ℕ)
    (modes : List RSPComputationMode) (originalTape : Str) (reference : Question 9)
    (markedTape : RSPMarkedTape modes.length) : Str :=
  let i := round / 2
  let coins := fun j => rspAttemptCoinsAt S κ L bits j originalTape
  let policy := markedTape.substitution d (rspIndexedMarkedKept C₀ modes.length d coins i)
  let A := rspIndexedRequest C₀ d modes coins i
  if round % 2 = 0 then rspMarkedFirstPacket A reference policy (coins i) else A.secondMessage

/-- The current outgoing packet is a function of private tape and round.
Past decoded G/B and abort records can change the accepted output, but
the fixed-duration message schedule does not read those records. -/
theorem rspIndexedMarkedMessage_online (S : QFHEScheme) (κ L bits C₀ d round : ℕ)
    (modes : List RSPComputationMode) (originalTape : Str) (reference : Question 9)
    (markedTape : RSPMarkedTape modes.length) (old : SourceCounters (round / 2) modes.length d)
    (hKept : rspIndexedMarkedKept C₀ modes.length d
      (fun j => rspAttemptCoinsAt S κ L bits j originalTape) (round / 2) = min modes.length old.keeps.val)
    (hMark : old.marks.val = SourceCounters.tapeCount markedTape.marks old.keeps.val) :
    let coins := fun j => rspAttemptCoinsAt S κ L bits j originalTape
    let A := rspIndexedRequest C₀ d modes coins (round / 2)
    let policy := if h : old.keeps.val < modes.length then
      sourceSubstitution old.marks.val d (markedTape.marks ⟨old.keeps.val, h⟩)
        (markedTape.families ⟨old.keeps.val, h⟩)
      else .real
    rspIndexedMarkedMessage S κ L bits C₀ d round modes originalTape reference markedTape =
      if round % 2 = 0 then rspMarkedFirstPacket A reference policy (coins (round / 2)) else A.secondMessage := by
  dsimp only [rspIndexedMarkedMessage]
  rw [markedTape.substitution_online old _ hKept hMark]

/-- The original verifier kept order itself already determines the same
capped prefix length, for every sequence of real raw replies. -/
theorem rspIndexedMarkedKept_length_retained (S : QFHEScheme)
    (κ L bits C₀ d i : ℕ) (modes : List RSPComputationMode)
    (originalTape : Str) (decode : RSPFirstDecoder) (reply : ℕ → Str × Str) :
    (rspIndexedLog decode C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j originalTape) reply i).retained.length =
      rspIndexedMarkedKept C₀ modes.length d (fun j => rspAttemptCoinsAt S κ L bits j originalTape) i := by
  simp [rspIndexedLog, rspIndexedMarkedKept]

def RSPMarkedTape.markWord {K : ℕ} (tape : RSPMarkedTape K) : Str := List.ofFn tape.marks

private def familyFlags (f : Option SourceDefectFamily) : Str :=
  List.ofFn fun i : Fin 121 => decide (sourceDefectFamilyIndex f = i)

def RSPMarkedTape.familyWords {K : ℕ} (tape : RSPMarkedTape K) : List Str :=
  List.ofFn (fun i => familyFlags (tape.families i)) ++ [familyFlags none]

theorem RSPMarkedTape.familyWords_read {K : ℕ} (tape : RSPMarkedTape K) (kept : ℕ) (h : kept ≤ K) :
    let hk : kept < tape.familyWords.length := by simp [RSPMarkedTape.familyWords]; omega
    tape.familyWords[kept]'hk = familyFlags (tape.familyAt kept) := by
  dsimp only
  by_cases hk : kept < K
  · have hi : kept < (List.ofFn (fun i => familyFlags (tape.families i))).length := by simpa using hk
    simp only [RSPMarkedTape.familyWords, List.getElem_append_left hi, List.getElem_ofFn, RSPMarkedTape.familyAt, dif_pos hk]
  · have he : kept = K := by omega
    subst kept
    simp [RSPMarkedTape.familyWords, RSPMarkedTape.familyAt, List.getElem_append_right]

theorem RSPMarkedTape.markWord_read {K : ℕ} (tape : RSPMarkedTape K) (kept : ℕ) :
    tape.markWord.getD kept false = SourceCounters.nextTapeMark tape.marks kept := by
  by_cases h : kept < K
  · have hi : kept < tape.markWord.length := by simpa only [RSPMarkedTape.markWord, List.length_ofFn] using h
    rw [List.getD_eq_getElem _ _ hi]
    simp only [RSPMarkedTape.markWord, List.getElem_ofFn, SourceCounters.nextTapeMark, dif_pos h]
  · have hi : tape.markWord.length ≤ kept := by
      simpa only [RSPMarkedTape.markWord, List.length_ofFn] using Nat.le_of_not_gt h
    rw [List.getD_eq_default _ _ hi]
    simp only [SourceCounters.nextTapeMark, dif_neg h]

theorem RSPMarkedTape.markWord_count {K : ℕ} (tape : RSPMarkedTape K) (kept : ℕ) :
    (tape.markWord.take kept).count true = SourceCounters.tapeCount tape.marks kept := by
  induction kept with
  | zero => simp [SourceCounters.tapeCount_zero]
  | succ kept ih =>
    rw [SourceCounters.tapeCount_succ, ← ih]
    by_cases hi : kept < tape.markWord.length
    · rw [List.take_succ_eq_append_getElem hi, List.count_append,
        ← tape.markWord_read, List.getD_eq_getElem _ _ hi]
      cases tape.markWord[kept] <;> rfl
    · have h₁ : tape.markWord.length ≤ kept := Nat.le_of_not_gt hi
      have h₂ : tape.markWord.length ≤ kept + 1 := h₁.trans (Nat.le_succ _)
      rw [List.take_of_length_le h₁, List.take_of_length_le h₂, ← tape.markWord_read, List.getD_eq_default _ _ h₁]
      rfl

private def crossedBudget (kept K seen d : ℕ) : Bool := decide (kept < K ∧ seen < d)

private theorem crossedBudget_program :
    HasProgram (fun a : Fin 4 → ℕ => (crossedBudget (a 0) (a 1) (a 2) (a 3)).toNat) := by
  have h := ifLt (argument (0 : Fin 4)) (argument 1)
    (ifLt (argument 2) (argument 3) (constant 1) (constant 0)) (constant 0)
  convert h using 1
  funext a
  by_cases h₁ : a 0 < a 1 <;> by_cases h₂ : a 2 < a 3 <;> simp [crossedBudget, h₁, h₂]

def rspIndexedMarkedStaticInput (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode)
    (originalTape : Str) (aux : RSPMarkedTape modes.length) : Str :=
  tup [rspIndexedRequestInput C₀ d κ L bits (round / 2) modes originalTape, aux.markWord,
    tup aux.familyWords, unary modes.length, unary d, unary (round % 2)]

/-- Prepare the indexed request and its policy word entirely from the
protected tape. This packing is shared by the original runtime message
program and the one with independently sampled forced axes. -/
theorem rspIndexedMarkedStaticPacking_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ pack : Str → Str, PolyTimeComputable pack ∧
      ∀ (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode) (originalTape : Str)
        (aux : RSPMarkedTape modes.length), 1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let i := round / 2
        let nKeep := rspIndexedMarkedKept C₀ modes.length d
          (fun j => rspAttemptCoinsAt S κ L bits j originalTape) i
        let prior := if nKeep < modes.length then SourceCounters.tapeCount aux.marks nKeep else d
        pack (rspIndexedMarkedStaticInput C₀ d κ L bits round modes originalTape aux) =
          tup [unary (round % 2), rspMarkedRuntimeInput C₀ d κ L bits i prior modes originalTape
            (SourceCounters.nextTapeMark aux.marks nKeep) (aux.familyAt nKeep)] := by
  obtain ⟨count, hCount, hCountEq⟩ := rspIndexedKeepCount_polytime hS
  obtain ⟨take, hTake, hTakeEq⟩ := takePrefix_polytime
  obtain ⟨budget, hBudget, hBudgetEq⟩ := crossedBudget_program
  obtain ⟨slot, hSlot, hSlotEq⟩ := rspMarkedSlot_polytime hCount
  obtain ⟨read, hRead, hReadEq⟩ := RSPTapeField.read_polytime
  let readBool (w : Str) := [w.getD 0 false]
  obtain ⟨bit, hBit, hBitEq⟩ := FiniteStateReadout.bounded_polytime 1 readBool
  choose field hField hF using (fun j : Fin 6 => tupField_polytime j)
  obtain ⟨getRow, hGetRow, hGetRowEq⟩ := tupField_polytime (0 : Fin 2)
  let row := getRow ∘ field 0
  have hRow := hGetRow.comp (hField 0)
  let kept := count ∘ row
  have hKept := hCount.comp hRow
  let markPrefix (w : Str) := take (tup [kept w, field 1 w])
  have hPrefix := hTake.comp (hKept.tup2 (hField 1))
  let tally := StringTransducers.rewriteBits [] [] (fun b => if b then [true] else [])
  have hTally : PolyTimeComputable tally := StringTransducers.rewriteBits_polytime ..
  have hTallyEq (w : Str) : tally w = unary (w.count true) := by
    induction w with
    | nil => rfl
    | cons b tl ih => cases b <;> simp_all [tally, StringTransducers.rewriteBits, unary, List.replicate_succ]
  let seen := tally ∘ markPrefix
  let budgetArgs (w : Str) := tup [kept w, field 3 w, seen w, field 4 w]
  have hBudgetArgs : PolyTimeComputable budgetArgs := by
    apply tuple_polytime [kept, field 3, seen, field 4]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hKept
    · exact hField 3
    · exact hTally.comp hPrefix
    · exact hField 4
  let live := bit ∘ budget ∘ budgetArgs
  have hLive := hBit.comp (hBudget.comp hBudgetArgs)
  let frame := TicketWordAssembly.affineField 1 0
  let wrap := StringTransducers.rewriteBits (encNat 1) [] (fun b => [b])
  have hWrap : PolyTimeComputable wrap := StringTransducers.rewriteBits_polytime ..
  let nextMark (w : Str) := read (frame (kept w) ++ wrap (field 1 w))
  have hNext := hRead.comp (((TicketWordAssembly.affineField_polytime 1 0).comp hKept).append (hWrap.comp (hField 1)))
  let nextFamily (w : Str) := slot (tup [row w, field 2 w])
  have hNextFamily := hSlot.comp (hRow.tup2 (hField 2))
  let controls (w : Str) := live w ++ nextMark w ++ nextFamily w
  have hControls := (hLive.append hNext).append hNextFamily
  let packed (w : Str) := tup [field 5 w, tup [field 0 w, controls w]]
  have hPack := (hField 5).tup2 ((hField 0).tup2 hControls)
  refine ⟨packed, hPack, ?_⟩
  intro C₀ d κ L bits round modes originalTape aux hC hd hK
  let i := round / 2
  let r := tup [rspReplayHeader C₀ modes.length d κ L bits originalTape, unary i]
  let original := rspIndexedRequestInput C₀ d κ L bits i modes originalTape
  let nKeep := rspIndexedMarkedKept C₀ modes.length d (fun j => rspAttemptCoinsAt S κ L bits j originalTape) i
  let prior := SourceCounters.tapeCount aux.marks nKeep
  let mark := SourceCounters.nextTapeMark aux.marks nKeep
  let selected := aux.familyAt nKeep
  let w := rspIndexedMarkedStaticInput C₀ d κ L bits round modes originalTape aux
  let fields : Fin 6 → Str := ![original, aux.markWord, tup aux.familyWords, unary modes.length, unary d, unary (round % 2)]
  have hGet (k : Fin 6) : field k w = fields k := hF k fields
  have hR : row w = r := by
    change getRow (field 0 w) = _
    rw [hGet]
    exact hGetRowEq ![r, rspModeWord modes]
  have hKeepR : count r = unary nKeep := hCountEq C₀ modes.length d κ L bits i originalTape hC hd hK
  have hKeepEq : kept w = unary nKeep := by
    change count (row w) = _
    rw [hR, hKeepR]
  have hCountLe : nKeep ≤ modes.length := by
    dsimp only [nKeep, rspIndexedMarkedKept]
    rw [rspKeptIndices_count]
    exact min_le_left ..
  have hSeen : seen w = unary prior := by
    change tally (take (tup [kept w, field 1 w])) = _
    rw [hKeepEq, hGet]
    change tally (take (tup [unary nKeep, aux.markWord])) = _
    rw [hTakeEq, hTallyEq, aux.markWord_count]
  have hReadBudget : budget (budgetArgs w) = unary (crossedBudget nKeep modes.length prior d).toNat := by
    simp only [budgetArgs, hKeepEq, hGet, hSeen]
    exact hBudgetEq ![nKeep, modes.length, prior, d]
  have hLiveEq : live w = [crossedBudget nKeep modes.length prior d] := by
    change bit (budget (budgetArgs w)) = _
    rw [hReadBudget]
    cases h : crossedBudget nKeep modes.length prior d <;>
      rw [hBitEq _ (by simp [unary])] <;> rfl
  have hMarkEq : nextMark w = [mark] := by
    unfold nextMark
    rw [hKeepEq, hGet]
    change read (frame (unary nKeep) ++ wrap aux.markWord) = _
    rw [show frame (unary nKeep) = encNat nKeep by simp [frame, TicketWordAssembly.affineField_spec],
      show wrap aux.markWord = encNat 1 ++ aux.markWord by simp [wrap, StringTransducers.rewriteBits], hReadEq]
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Nat.add_zero, aux.markWord_read]
    rfl
  have hFamilyEq : nextFamily w = familyFlags selected := by
    unfold nextFamily
    rw [hR, hGet]
    change slot (tup [r, tup aux.familyWords]) = _
    have hIn : nKeep < aux.familyWords.length := by
      simpa [RSPMarkedTape.familyWords] using Nat.lt_succ_of_le hCountLe
    rw [hSlotEq r aux.familyWords nKeep hKeepR hIn]
    exact aux.familyWords_read nKeep hCountLe
  let virtualPrior := if nKeep < modes.length then prior else d
  have hFlags : controls w = rspMarkedPolicyWord virtualPrior d mark selected := by
    change live w ++ nextMark w ++ nextFamily w = _
    rw [hLiveEq, hMarkEq, hFamilyEq]
    change [crossedBudget nKeep modes.length prior d, mark] ++ familyFlags selected =
      [decide (virtualPrior < d), mark] ++ familyFlags selected
    congr 1
    by_cases h : nKeep < modes.length <;> simp [crossedBudget, virtualPrior, h]
  have hIn : packed w = tup [unary (round % 2), rspMarkedRuntimeInput C₀ d κ L bits i virtualPrior modes originalTape mark selected] := by
    simp only [packed, hGet, hFlags, rspMarkedRuntimeInput]
    rfl
  exact hIn

/-- The padded policy for the complete fixed source run participates in
exactly the original marked substitution, even after the bank is full. -/
theorem RSPMarkedTape.substitution_eq_static {K : ℕ} (aux : RSPMarkedTape K) (d kept : ℕ) :
    let prior := if kept < K then SourceCounters.tapeCount aux.marks kept else d
    sourceSubstitution prior d (SourceCounters.nextTapeMark aux.marks kept) (aux.familyAt kept) =
      aux.substitution d kept := by
  intro prior
  by_cases h : kept < K <;> simp [RSPMarkedTape.substitution,prior,h,sourceSubstitution]

/-- Every public request in the original marked experiment can be
computed from the tape before the first prover response. -/
theorem rspIndexedMarkedStaticMessage_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode) (originalTape : Str)
        (aux : RSPMarkedTape modes.length), 1 ≤ C₀ → 0 < d → d ≤ modes.length →
        f (rspIndexedMarkedStaticInput C₀ d κ L bits round modes originalTape aux) =
          rspIndexedMarkedMessage S κ L bits C₀ d round modes originalTape reference aux := by
  obtain ⟨pack,hPack,hPacked⟩ := rspIndexedMarkedStaticPacking_polytime hS
  obtain ⟨emit,hEmit,hEmitEq⟩ := rspMarkedRuntimeMessage_polytime hS reference
  refine ⟨emit ∘ pack,hEmit.comp hPack,?_⟩
  intro C₀ d κ L bits round modes originalTape aux hC hd hK
  change emit (pack (rspIndexedMarkedStaticInput C₀ d κ L bits round modes originalTape aux)) = _
  rw [hPacked C₀ d κ L bits round modes originalTape aux hC hd hK,hEmitEq _ _ _ _ _ _ _ _ _ _ _ hC hd hK]
  simp only [rspMarkedRuntimeMessage,rspIndexedMarkedMessage,aux.substitution_eq_static]

end QSampVerif.HNTest
