import Theorems.Lem_QSampVerif_NativeMarkedCounterReadout

set_option autoImplicit false
set_option maxRecDepth 3400
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators Classical

variable {S : QFHEScheme} {κ L bits : ℕ}

private theorem keptIndices_coins_congr (C₀ K d i : ℕ) (a b : ℕ → RSPAttemptCoins S κ L bits)
    (h : ∀ j < i, a j = b j) :
    rspKeptIndices (rspIndexedChoice C₀ K d a) K i = rspKeptIndices (rspIndexedChoice C₀ K d b) K i := by
  unfold rspKeptIndices
  congr 1
  apply List.filter_congr
  intro j hj
  simp only [rspIndexedChoice, h j (List.mem_range.mp hj)]

theorem rspIndexedRequest_prefix_congr (C₀ d i : ℕ) (modes : List RSPComputationMode) (a b : ℕ → RSPAttemptCoins S κ L bits)
    (h : ∀ j ≤ i, a j = b j) : rspIndexedRequest C₀ d modes a i = rspIndexedRequest C₀ d modes b i := by
  have hKept := keptIndices_coins_congr C₀ modes.length d i a b (fun j hj => h j hj.le)
  unfold rspIndexedRequest
  rw [hKept, h i le_rfl]

/-- A call consults only the marked tape through its current retained slot.
When all slots are filled its request is already in the real continuation. -/
theorem RSPMarkedTape.substitution_prefix_congr {K : ℕ} (a b : RSPMarkedTape K) (d kept : ℕ)
    (hMarks : ∀ i : Fin K, i.val ≤ kept → a.marks i = b.marks i)
    (hFamily : ∀ i : Fin K, i.val = kept → a.families i = b.families i) :
    a.substitution d kept = b.substitution d kept := by
  by_cases h : kept < K
  · have hCount : SourceCounters.tapeCount a.marks kept = SourceCounters.tapeCount b.marks kept := by
      unfold SourceCounters.tapeCount
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val < kept
      · rw [if_pos hi, if_pos hi, hMarks i hi.le]
      · simp [hi]
    simp [RSPMarkedTape.substitution, h, RSPMarkedTape.familyAt, SourceCounters.nextTapeMark,
      hCount, hFamily ⟨kept, h⟩ rfl, hMarks ⟨kept, h⟩ le_rfl]
  · simp [RSPMarkedTape.substitution, h]

/-- The compiled request at a round needs only earlier original coins,
its own original coin block, and marked data up to its current slot. -/
theorem rspIndexedMarkedMessage_prefix_congr (S : QFHEScheme) (κ L bits C₀ d round : ℕ)
    (modes : List RSPComputationMode) (a b : Str) (reference : Question 9) (aux₀ aux₁ : RSPMarkedTape modes.length)
    (hCoins : ∀ j ≤ round / 2, rspAttemptCoinsAt S κ L bits j a = rspAttemptCoinsAt S κ L bits j b)
    (hMarks : ∀ i : Fin modes.length, i.val ≤ rspIndexedMarkedKept C₀ modes.length d
      (fun j => rspAttemptCoinsAt S κ L bits j a) (round / 2) → aux₀.marks i = aux₁.marks i)
    (hFamily : ∀ i : Fin modes.length, i.val = rspIndexedMarkedKept C₀ modes.length d
      (fun j => rspAttemptCoinsAt S κ L bits j a) (round / 2) → aux₀.families i = aux₁.families i) :
    rspIndexedMarkedMessage S κ L bits C₀ d round modes a reference aux₀ =
      rspIndexedMarkedMessage S κ L bits C₀ d round modes b reference aux₁ := by
  let coins₀ := fun j => rspAttemptCoinsAt S κ L bits j a
  let coins₁ := fun j => rspAttemptCoinsAt S κ L bits j b
  let i := round / 2
  have hKept : rspIndexedMarkedKept C₀ modes.length d coins₀ i = rspIndexedMarkedKept C₀ modes.length d coins₁ i :=
    congrArg List.length (keptIndices_coins_congr C₀ modes.length d i coins₀ coins₁ (fun j hj => hCoins j hj.le))
  have hRequest := rspIndexedRequest_prefix_congr C₀ d i modes coins₀ coins₁ hCoins
  have hPolicy : aux₀.substitution d (rspIndexedMarkedKept C₀ modes.length d coins₀ i) =
      aux₁.substitution d (rspIndexedMarkedKept C₀ modes.length d coins₁ i) := by
    rw [← hKept]
    exact aux₀.substitution_prefix_congr aux₁ d _ hMarks hFamily
  have hCurrent : coins₀ i = coins₁ i := hCoins i le_rfl
  change (if round % 2 = 0 then rspMarkedFirstPacket (rspIndexedRequest C₀ d modes coins₀ i) reference
    (aux₀.substitution d (rspIndexedMarkedKept C₀ modes.length d coins₀ i)) (coins₀ i) else
    (rspIndexedRequest C₀ d modes coins₀ i).secondMessage) = _
  rw [hRequest, hPolicy, hCurrent]
  rfl

/-- Changing a future original coin block leaves every earlier emitted
public message identical, with all marked and quantum records unrestricted. -/
theorem rspIndexedMarkedMessage_update_future (S : QFHEScheme) (κ L bits C₀ d round N : ℕ)
    (modes : List RSPComputationMode) (reference : Question 9) (aux : RSPMarkedTape modes.length)
    (blocks : Fin N → Qubits (rspAttemptCoinWidth S κ L bits))
    (j : Fin N) (new : Qubits (rspAttemptCoinWidth S κ L bits)) (h : round / 2 < j.val) :
    let e := rspCoinTapeBlocks N (rspAttemptCoinWidth S κ L bits)
    rspIndexedMarkedMessage S κ L bits C₀ d round modes (List.ofFn (e.symm (Function.update blocks j new))) reference aux =
      rspIndexedMarkedMessage S κ L bits C₀ d round modes (List.ofFn (e.symm blocks)) reference aux := by
  dsimp only
  apply rspIndexedMarkedMessage_prefix_congr
  · intro k hk
    let f : Fin N := ⟨k, (hk.trans_lt h).trans j.isLt⟩
    rw [← show f.val = k from rfl, rspAttemptCoinsAt_block S κ L bits N _ f, rspAttemptCoinsAt_block S κ L bits N _ f,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, Function.update_of_ne]
    exact fun hEq => (Nat.ne_of_lt (hk.trans_lt h)) (congrArg Fin.val hEq)
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

/-- Replaying the counter event at time `n` reads only completed attempts.
In particular its exact replayer is blind to the next original coin block. -/
theorem rspIndexedMarkedCounters_prefix_congr (decode : RSPFirstDecoder) (C₀ d n : ℕ)
    (modes : List RSPComputationMode) (a b : ℕ → RSPAttemptCoins S κ L bits) (r₀ r₁ : ℕ → Str × Str)
    (tape : RSPMarkedTape modes.length) (bad₀ bad₁ expected₀ expected₁ : ℕ → Bool)
    (hCoins : ∀ j < n, a j = b j) (hReplies : ∀ j < n, r₀ j = r₁ j)
    (hBad : ∀ j < n, bad₀ j = bad₁ j) (hExpected : ∀ j < n, expected₀ j = expected₁ j) :
    rspIndexedMarkedCounters decode C₀ d modes a r₀ tape bad₀ expected₀ n =
      rspIndexedMarkedCounters decode C₀ d modes b r₁ tape bad₁ expected₁ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hSmall (j : ℕ) (hj : j < n) : j < n+1 := hj.trans (Nat.lt_succ_self n)
    have hOld := ih (fun j hj => hCoins j (hSmall j hj)) (fun j hj => hReplies j (hSmall j hj))
      (fun j hj => hBad j (hSmall j hj)) (fun j hj => hExpected j (hSmall j hj))
    have hCurrent := hCoins n (Nat.lt_succ_self n)
    have hChoice : rspIndexedChoice C₀ modes.length d a n = rspIndexedChoice C₀ modes.length d b n := by
      simp only [rspIndexedChoice, hCurrent]
    have hRequest := rspIndexedRequest_prefix_congr C₀ d n modes a b (fun j hj => hCoins j (Nat.lt_succ_of_le hj))
    have hWin : rspIndexedWin decode C₀ d modes a r₀ n = rspIndexedWin decode C₀ d modes b r₁ n := by
      simp only [rspIndexedWin, hRequest, hCurrent, hReplies n (Nat.lt_succ_self n)]
    simp only [rspIndexedMarkedCounters, hOld, rspIndexedMarkedCounterReport, hChoice, hWin,
      hBad n (Nat.lt_succ_self n), hExpected n (Nat.lt_succ_self n)]

/-- The terminal prefix at a reached-slot cutoff is independent of all
marks and families at and after that cutoff. This includes both the
counted failures and the absorbing abort flag. -/
theorem rspIndexedMarkedCounters_unreached_slots (decode : RSPFirstDecoder) (C₀ d : ℕ)
    (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str)
    (aux₀ aux₁ : RSPMarkedTape modes.length) (bad expectedBad : ℕ → Bool) (cut n : ℕ)
    (hMarks : ∀ j : Fin modes.length, j.val < cut → aux₀.marks j = aux₁.marks j)
    (hFamily : ∀ j : Fin modes.length, j.val < cut → aux₀.families j = aux₁.families j)
    (hLimit : rspIndexedMarkedKept C₀ modes.length d coins n ≤ cut) :
    rspIndexedMarkedCounters decode C₀ d modes coins reply aux₀ bad expectedBad n =
      rspIndexedMarkedCounters decode C₀ d modes coins reply aux₁ bad expectedBad n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let choose := rspIndexedChoice C₀ modes.length d coins
    let slots := rspKeptIndices choose modes.length
    have hGrow : (slots n).length ≤ (slots (n + 1)).length := by
      dsimp only [slots]
      rw [rspKeptIndices_succ]
      split <;> simp
    have hOld := ih (hGrow.trans hLimit)
    simp only [rspIndexedMarkedCounters, ← hOld]
    let c := rspIndexedMarkedCounters decode C₀ d modes coins reply aux₀ bad expectedBad n
    change (rspIndexedMarkedCounterReport decode C₀ d modes coins reply aux₀ bad expectedBad n c.keeps.val).advance c =
      (rspIndexedMarkedCounterReport decode C₀ d modes coins reply aux₁ bad expectedBad n c.keeps.val).advance c
    congr 1
    unfold rspIndexedMarkedCounterReport
    by_cases hChoose : choose n = true
    · have hc : rspIndexedChoice C₀ modes.length d coins n = true := hChoose
      rw [if_pos hc, if_pos hc]
      by_cases hFit : c.keeps.val < modes.length
      · have hKept := (rspIndexedMarkedCounters_log decode C₀ d modes coins reply aux₀ bad expectedBad n).1
        change c.keeps.val = (List.filter choose (List.range n)).length at hKept
        have hSlots : (slots n).length = c.keeps.val := by
          dsimp only [slots]
          rw [rspKeptIndices_count, ← hKept, min_eq_right hFit.le]
        have hNext : (slots (n+1)).length = c.keeps.val + 1 := by
          dsimp only [slots] at hSlots ⊢
          rw [rspKeptIndices_succ, hSlots, hChoose]
          simp [hFit, hSlots]
        have hCut : c.keeps.val < cut := by
          change (slots (n+1)).length ≤ cut at hLimit
          omega
        simp only [SourceCounters.nextTapeMark, RSPMarkedTape.familyAt, hFit, dite_true,
          hMarks ⟨c.keeps.val, hFit⟩ hCut, hFamily ⟨c.keeps.val, hFit⟩ hCut]
      · simp [SourceCounters.nextTapeMark, RSPMarkedTape.familyAt, hFit]
    · have hc : ¬rspIndexedChoice C₀ modes.length d coins n = true := hChoose
      rw [if_neg hc, if_neg hc]

end QSampVerif.HNTest
