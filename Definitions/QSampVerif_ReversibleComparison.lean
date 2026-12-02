import Mathlib

set_option autoImplicit false

namespace QSampVerif

/-- Classical reversible gates, before translation to real quantum instructions. -/
inductive ReversibleBitGate where
  | flip (target : ℕ)
  | toffoli (control₁ control₂ target : ℕ)

namespace ReversibleBitGate

/-- Apply a classical reversible gate to a basis assignment. -/
def apply (g : ReversibleBitGate) (s : ℕ → Bool) : ℕ → Bool :=
  match g with
  | .flip t => Function.update s t (!s t)
  | .toffoli x y t => Function.update s t (xor (s t) (s x && s y))

/-- The wires read or modified by a gate. -/
def wires : ReversibleBitGate → List ℕ
  | .flip t => [t]
  | .toffoli x y t => [x, y, t]

/-- Both controls must be outside the target of a reversible gate. -/
def Valid : ReversibleBitGate → Prop
  | .flip _ => True
  | .toffoli x y t => x ≠ y ∧ x ≠ t ∧ y ≠ t

theorem involutive (g : ReversibleBitGate) (h : g.Valid) : Function.Involutive g.apply := by
  intro s
  funext i
  cases g with
  | flip t =>
    by_cases hi : i = t
    · subst i
      simp [apply]
    · simp [apply, hi]
  | toffoli x y t =>
    obtain ⟨_, hx, hy⟩ := h
    by_cases hi : i = t
    · subst i
      simp only [apply, Function.update_self, Function.update_of_ne hx, Function.update_of_ne hy]
      cases s t <;> cases (s x && s y) <;> rfl
    · simp [apply, hi]

/-- Apply gates in time order. -/
def run (gates : List ReversibleBitGate) (s : ℕ → Bool) : ℕ → Bool :=
  gates.foldl (fun state g => g.apply state) s

theorem run_append (u v : List ReversibleBitGate) (s : ℕ → Bool) :
    run (u ++ v) s = run v (run u s) := List.foldl_append ..

/-- Reverse the gate list to uncompute scratch registers. -/
theorem run_reverse_after (gates : List ReversibleBitGate) (s : ℕ → Bool)
    (h : ∀ g ∈ gates, g.Valid) : run gates.reverse (run gates s) = s := by
  induction gates generalizing s with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, run_append]
    change g.apply (run gs.reverse (run gs (g.apply s))) = s
    rw [ih _ (fun k hk => h k (List.mem_cons_of_mem _ hk))]
    exact involutive g (h g (List.mem_cons_self)) s

/-- Rename wires by an injective placement into a larger circuit. -/
def relabel (f : ℕ → ℕ) : ReversibleBitGate → ReversibleBitGate
  | .flip t => .flip (f t)
  | .toffoli x y t => .toffoli (f x) (f y) (f t)

theorem relabel_valid (f : ℕ → ℕ) (hf : Function.Injective f) (g : ReversibleBitGate) (hg : g.Valid) :
    (g.relabel f).Valid := by
  cases g with
  | flip => trivial
  | toffoli x y t => exact ⟨hf.ne hg.1, hf.ne hg.2.1, hf.ne hg.2.2⟩

private theorem apply_relabel (f : ℕ → ℕ) (hf : Function.Injective f) (g : ReversibleBitGate)
    (s : ℕ → Bool) : (g.relabel f).apply s ∘ f = g.apply (s ∘ f) := by
  funext i
  cases g <;> simp [relabel, apply, Function.update_apply, hf.eq_iff]

theorem run_relabel (f : ℕ → ℕ) (hf : Function.Injective f) (gates : List ReversibleBitGate)
    (s : ℕ → Bool) : run (gates.map (relabel f)) s ∘ f = run gates (s ∘ f) := by
  induction gates generalizing s with
  | nil => rfl
  | cons g gs ih =>
    change run (gs.map (relabel f)) ((g.relabel f).apply s) ∘ f = run gs (g.apply (s ∘ f))
    rw [ih, apply_relabel _ hf]

theorem run_relabel_fixed (f : ℕ → ℕ) (gates : List ReversibleBitGate)
    (s : ℕ → Bool) (i : ℕ) (hi : ∀ j, i ≠ f j) :
    run (gates.map (relabel f)) s i = s i := by
  induction gates generalizing s with
  | nil => rfl
  | cons g gs ih =>
    change run (gs.map (relabel f)) ((g.relabel f).apply s) i = s i
    rw [ih]
    cases g <;> simp [relabel, apply, hi]

end ReversibleBitGate

open ReversibleBitGate

/-- Add a more significant bit to the lower-prefix comparison result. -/
def compareBit (x previous threshold : Bool) : Bool :=
  if threshold then !x || previous else !x && previous

/-- Compute a comparison flag in a clean scratch bit, with both controls restored. -/
def compareBitGates (x previous out : ℕ) (threshold : Bool) : List ReversibleBitGate :=
  if threshold then
    [.flip previous, .toffoli x previous out, .flip previous, .flip out]
  else
    [.flip x, .toffoli x previous out, .flip x]

private theorem compareBitGates_run (x previous out : ℕ) (threshold : Bool) (s : ℕ → Bool)
    (hxp : x ≠ previous) (hxo : x ≠ out) (hpo : previous ≠ out) (hClean : s out = false) :
    run (compareBitGates x previous out threshold) s =
      Function.update s out (compareBit (s x) (s previous) threshold) := by
  funext i
  by_cases hi : i = out
  · subst i
    cases threshold <;> cases hx : s x <;> cases hp : s previous <;>
      simp [compareBitGates, run, apply, compareBit, hxp, hxp.symm, hxo, hxo.symm, hpo, hpo.symm,
        hClean, hx, hp]
  · by_cases hxi : i = x
    · subst i
      cases threshold <;>
        simp [compareBitGates, run, apply, hxp, hxp.symm, hxo, hxo.symm]
    · by_cases hpi : i = previous
      · subst i
        cases threshold <;>
          simp [compareBitGates, run, apply, hxp, hxp.symm, hpo, hpo.symm]
      · cases threshold <;>
          simp [compareBitGates, run, apply, hi, hxi, hpi]

/-- Comparison of a little-endian, constant threshold with a prefix of the ticket.
Wire `width + start` contains the preceding comparison result. Subsequent flags use
one fresh scratch wire per bit. -/
def comparePrefixGates (width : ℕ) : (start : ℕ) → List Bool → List ReversibleBitGate
  | _, [] => []
  | start, b :: bits =>
    compareBitGates start (width + start) (width + start + 1) b ++
      comparePrefixGates width (start + 1) bits

/-- Compare the lower prefix first and add one more significant bit at every step. -/
def comparePrefix : (ℕ → Bool) → ℕ → Bool → List Bool → Bool
  | _, _, previous, [] => previous
  | s, start, previous, b :: bits =>
    comparePrefix s (start + 1) (compareBit (s start) previous b) bits

private theorem comparePrefix_congr (s t : ℕ → Bool) (start : ℕ) (initial : Bool)
    (threshold : List Bool) (h : ∀ i, start ≤ i → i < start + threshold.length → s i = t i) :
    comparePrefix s start initial threshold = comparePrefix t start initial threshold := by
  induction threshold generalizing start initial with
  | nil => rfl
  | cons b bits ih =>
    simp only [comparePrefix]
    rw [h start le_rfl (by simp)]
    exact ih (start + 1) _ (fun i hlo hhi => h i (by omega) (by simp; omega))

theorem comparePrefixGates_result (width start : ℕ) (threshold : List Bool) (s : ℕ → Bool)
    (hBound : start + threshold.length ≤ width)
    (hClean : ∀ j, 0 < j → j ≤ threshold.length → s (width + start + j) = false) :
    run (comparePrefixGates width start threshold) s (width + start + threshold.length) =
      comparePrefix s start (s (width + start)) threshold := by
  induction threshold generalizing start s with
  | nil => rfl
  | cons b bits ih =>
    have hLength : (b :: bits).length = bits.length + 1 := rfl
    have hWidth : 0 < width := by omega
    rw [comparePrefixGates, run_append,
      compareBitGates_run _ _ _ _ _ (by omega) (by omega) (by omega)
        (hClean 1 (by omega) (by omega))]
    rw [show width + start + (b :: bits).length = width + (start + 1) + bits.length by omega]
    let next := Function.update s (width + start + 1) (compareBit (s start) (s (width + start)) b)
    change run (comparePrefixGates width (start + 1) bits) next
      (width + (start + 1) + bits.length) = _
    rw [ih (start + 1) next (by omega)]
    · rw [show width + (start + 1) = width + start + 1 by omega]
      simp only [comparePrefix, next, Function.update_self]
      apply comparePrefix_congr
      intro i _ hi
      rw [Function.update_of_ne (show i ≠ width + start + 1 by omega)]
    · intro j hj hj'
      simp only [next, Function.update_of_ne (show width + (start + 1) + j ≠ width + start + 1 by omega)]
      rw [show width + (start + 1) + j = width + start + (j + 1) by omega]
      exact hClean (j + 1) (by omega) (by omega)

/-- Only the comparison flags that start clean are modified by the comparator. -/
theorem comparePrefixGates_preserves (width start : ℕ) (threshold : List Bool) (s : ℕ → Bool)
    (hBound : start + threshold.length ≤ width)
    (hClean : ∀ j, 0 < j → j ≤ threshold.length → s (width + start + j) = false)
    (i : ℕ) (hi : i ≤ width + start ∨ width + start + threshold.length < i) :
    run (comparePrefixGates width start threshold) s i = s i := by
  induction threshold generalizing start s with
  | nil => rfl
  | cons b bits ih =>
    have hLength : (b :: bits).length = bits.length + 1 := rfl
    have hWidth : 0 < width := by omega
    rw [comparePrefixGates, run_append,
      compareBitGates_run _ _ _ _ _ (by omega) (by omega) (by omega)
        (hClean 1 (by omega) (by omega))]
    let next := Function.update s (width + start + 1) (compareBit (s start) (s (width + start)) b)
    change run (comparePrefixGates width (start + 1) bits) next i = s i
    rw [ih (start + 1) next (by omega) ?_ (by omega)]
    · exact Function.update_of_ne (show i ≠ width + start + 1 by omega) _ _
    · intro j hj hj'
      simp only [next, Function.update_of_ne (show width + (start + 1) + j ≠ width + start + 1 by omega)]
      rw [show width + (start + 1) + j = width + start + (j + 1) by omega]
      exact hClean (j + 1) (by omega) (by omega)

theorem comparePrefixGates_valid (width start : ℕ) (threshold : List Bool)
    (h : start + threshold.length ≤ width) :
    ∀ g ∈ comparePrefixGates width start threshold, g.Valid := by
  induction threshold generalizing start with
  | nil => simp [comparePrefixGates]
  | cons b bits ih =>
    intro g hg
    have hWidth : 0 < width := by simp at h; omega
    simp only [comparePrefixGates, List.mem_append] at hg
    rcases hg with hg | hg
    · have hG : ∀ k ∈ compareBitGates start (width + start) (width + start + 1) b, k.Valid := by
        have hxo : start ≠ width + start + 1 := by omega
        cases b <;> simp [compareBitGates, Valid, hWidth.ne', hxo]
      exact hG g hg
    · exact ih (start + 1) (by simpa using (show start + 1 + bits.length ≤ width by simp at h; omega)) g hg

theorem comparePrefixGates_length (width start : ℕ) (threshold : List Bool) :
    (comparePrefixGates width start threshold).length ≤ 4 * threshold.length := by
  induction threshold generalizing start with
  | nil => rfl
  | cons b bits ih =>
    have h := ih (start + 1)
    cases b <;> simp [comparePrefixGates, compareBitGates] <;> omega

theorem comparePrefixGates_wires (width start : ℕ) (threshold : List Bool)
    (hBound : start + threshold.length ≤ width) :
    ∀ g ∈ comparePrefixGates width start threshold, ∀ i ∈ g.wires, i ≤ 2 * width := by
  induction threshold generalizing start with
  | nil => simp [comparePrefixGates]
  | cons b bits ih =>
    intro g hg
    simp only [comparePrefixGates, List.mem_append] at hg
    rcases hg with hg | hg
    · have hCurrent : ∀ k ∈ compareBitGates start (width + start) (width + start + 1) b,
          ∀ i ∈ k.wires, i ≤ 2 * width := by
        simp only [List.length_cons] at hBound
        cases b <;> simp [compareBitGates, wires] <;> omega
      exact hCurrent g hg
    · exact ih (start + 1) (by simpa only [List.length_cons, add_assoc, add_comm 1] using hBound) g hg

/-- Decode a little-endian ticket interval from a consecutive range of basis wires. -/
def ticketNumber (s : ℕ → Bool) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | start, n + 1 => (s start).toNat + 2 * ticketNumber s (start + 1) n

/-- The integer represented by a little-endian threshold. -/
def thresholdNumber : List Bool → ℕ
  | [] => 0
  | b :: bits => b.toNat + 2 * thresholdNumber bits

private theorem comparePrefix_value (s : ℕ → Bool) (start : ℕ) (initial : Bool)
    (threshold : List Bool) :
    let x := ticketNumber s start threshold.length
    let y := thresholdNumber threshold
    comparePrefix s start initial threshold = (decide (x < y) || (decide (x = y) && initial)) := by
  induction threshold generalizing start initial with
  | nil => simp [comparePrefix, ticketNumber, thresholdNumber]
  | cons c bits ih =>
    simp only [comparePrefix, List.length_cons, ticketNumber, thresholdNumber]
    rw [ih (start + 1) (compareBit (s start) initial c)]
    let X := ticketNumber s (start + 1) bits.length
    let Y := thresholdNumber bits
    by_cases hl : X < Y
    · have hFull : (s start).toNat + 2 * X < c.toNat + 2 * Y := by
        cases s start <;> cases c <;> simp_all [Bool.toNat] <;> omega
      simp [show ticketNumber s (start + 1) bits.length < thresholdNumber bits from hl, hFull, X, Y]
    · by_cases he : X = Y
      · change ticketNumber s (start + 1) bits.length = thresholdNumber bits at he
        rw [he]
        cases s start <;> cases c <;> cases initial <;> simp [compareBit, Bool.toNat]
      · have hStrict : Y < X := by omega
        have hFull : c.toNat + 2 * Y < (s start).toNat + 2 * X := by
          cases s start <;> cases c <;> simp_all [Bool.toNat] <;> omega
        simp [show ¬ ticketNumber s (start + 1) bits.length < thresholdNumber bits from hl,
          show ticketNumber s (start + 1) bits.length ≠ thresholdNumber bits from he,
          show ¬ (s start).toNat + 2 * X < c.toNat + 2 * Y from not_lt_of_gt hFull,
          show (s start).toNat + 2 * X ≠ c.toNat + 2 * Y from hFull.ne', X, Y]

/-- With clean scratch wires, the last flag is precisely the comparison of the binary
ticket with the constant threshold. -/
theorem compareTicketGates_result (threshold : List Bool) (s : ℕ → Bool)
    (hClean : ∀ j ≤ threshold.length, s (threshold.length + j) = false) :
    run (comparePrefixGates threshold.length 0 threshold) s (2 * threshold.length) =
      decide (ticketNumber s 0 threshold.length < thresholdNumber threshold) := by
  have h := comparePrefixGates_result threshold.length 0 threshold s (by simp)
    (fun j _ hj => by simpa using hClean j hj)
  simp only [Nat.add_zero] at h
  rw [two_mul, h, show s threshold.length = false by simpa using hClean 0 (by omega),
    comparePrefix_value]
  simp

private theorem ticketNumber_congr (s t : ℕ → Bool) (start width : ℕ)
    (h : ∀ i, start ≤ i → i < start + width → s i = t i) :
    ticketNumber s start width = ticketNumber t start width := by
  induction width generalizing start with
  | zero => rfl
  | succ width ih =>
    rw [ticketNumber, ticketNumber, h start le_rfl (by omega)]
    rw [ih (start + 1) (fun i hlo hhi => h i (by omega) (by omega))]

/-- Leave the ticket itself in place and move its comparison scratch wires. -/
def shiftComparisonScratch (width shift i : ℕ) : ℕ := if i < width then i else i + shift

private theorem shiftComparisonScratch_injective (width shift : ℕ) :
    Function.Injective (shiftComparisonScratch width shift) := by
  intro i j h
  unfold shiftComparisonScratch at h
  split_ifs at h <;> omega

/-- Compute the two comparisons for a half-open interval and set the final interval flag.
The ticket occupies the first `width` wires, and the comparisons use disjoint scratch blocks. -/
def intervalFlagGates (width : ℕ) (lower upper : List Bool) : List ReversibleBitGate :=
  comparePrefixGates width 0 lower ++
    (comparePrefixGates width 0 upper).map (relabel (shiftComparisonScratch width (width + 1))) ++
    [.flip (2 * width), .toffoli (2 * width) (3 * width + 1) (3 * width + 2), .flip (2 * width)]

private theorem interval_finish (a b c : ℕ) (s : ℕ → Bool)
    (hab : a ≠ b) (hac : a ≠ c) (hc : s c = false) :
    run [.flip a, .toffoli a b c, .flip a] s c = (!s a && s b) := by
  simp [apply, run, hab.symm, hac, hac.symm, hc]

theorem intervalFlagGates_result (width : ℕ) (lower upper : List Bool) (s : ℕ → Bool)
    (hLower : lower.length = width) (hUpper : upper.length = width)
    (hClean : ∀ j, width ≤ j → j ≤ 3 * width + 2 → s j = false) :
    run (intervalFlagGates width lower upper) s (3 * width + 2) =
      decide (thresholdNumber lower ≤ ticketNumber s 0 width ∧
        ticketNumber s 0 width < thresholdNumber upper) := by
  let L := comparePrefixGates width 0 lower
  let U := comparePrefixGates width 0 upper
  let f := shiftComparisonScratch width (width + 1)
  let l := run L s
  let u := run (U.map (relabel f)) l
  have hLclean (j : ℕ) (hj : j ≤ lower.length) : s (lower.length + j) = false :=
    hClean _ (by omega) (by omega)
  have hPreserve (i : ℕ) (hi : i ≤ width ∨ 2 * width < i) : l i = s i := by
    apply comparePrefixGates_preserves width 0 lower s (by omega)
    · intro j _ hj
      simpa [hLower] using hLclean j hj
    · omega
  have hLow : l (2 * width) = decide (ticketNumber s 0 width < thresholdNumber lower) := by
    simpa only [hLower] using compareTicketGates_result lower s hLclean
  have hUclean (j : ℕ) (hj : j ≤ upper.length) : (l ∘ f) (upper.length + j) = false := by
    change l (f (upper.length + j)) = false
    rw [show f (upper.length + j) = 2 * width + j + 1 by
      simp [f, shiftComparisonScratch, hUpper, Nat.not_lt.mpr (show width ≤ width + j by omega)]
      omega]
    rw [hPreserve _ (Or.inr (by omega))]
    exact hClean _ (by omega) (by omega)
  have hUF := congrFun (run_relabel f (shiftComparisonScratch_injective ..) U l) (2 * width)
  have hRead : ticketNumber (l ∘ f) 0 width = ticketNumber s 0 width := by
    apply ticketNumber_congr
    intro i _ hi
    change l (f i) = s i
    simp only [f, shiftComparisonScratch, if_pos (by omega : i < width)]
    exact hPreserve i (Or.inl (by omega))
  have hUp : u (3 * width + 1) =
      decide (ticketNumber s 0 width < thresholdNumber upper) := by
    have hLoc : f (2 * width) = 3 * width + 1 := by
      simp only [f, shiftComparisonScratch, if_neg (by omega : ¬2 * width < width)]
      omega
    have hCalc := compareTicketGates_result upper (l ∘ f) hUclean
    simp only [hUpper, hRead] at hCalc
    exact (show u (3 * width + 1) = run U (l ∘ f) (2 * width) from hLoc ▸ hUF).trans hCalc
  have hLow' : u (2 * width) = l (2 * width) := by
    apply run_relabel_fixed
    intro j
    simp only [f, shiftComparisonScratch]
    split <;> omega
  have hFlag : u (3 * width + 2) = false := by
    have hFixed : u (3 * width + 2) = l (3 * width + 2) := by
      -- The renamed comparator uses the original ticket and indices at most `3 * width + 1`.
      let j := 2 * width + 1
      have hLoc : f j = 3 * width + 2 := by
        simp only [j, f, shiftComparisonScratch, if_neg (by omega : ¬2 * width + 1 < width)]
        omega
      have hf := congrFun (run_relabel f (shiftComparisonScratch_injective ..) U l) j
      rw [Function.comp_apply, hLoc] at hf
      refine hf.trans ?_
      have hPres := comparePrefixGates_preserves width 0 upper (l ∘ f) (by omega)
        (fun k _ hk => by simpa [hUpper] using hUclean k hk) j (Or.inr (by dsimp [j]; omega))
      simpa only [Function.comp_apply, hLoc] using hPres
    rw [hFixed, hPreserve _ (Or.inr (by omega))]
    exact hClean _ (by omega) le_rfl
  rw [intervalFlagGates, run_append, run_append]
  change run _ u (3 * width + 2) = _
  rw [interval_finish _ _ _ u (by omega) (by omega) hFlag, hLow', hLow, hUp]
  by_cases hlo : ticketNumber s 0 width < thresholdNumber lower <;>
    by_cases hup : ticketNumber s 0 width < thresholdNumber upper <;>
      simp [hlo, hup, Nat.not_lt.mp, show ¬ thresholdNumber lower ≤ ticketNumber s 0 width ↔
        ticketNumber s 0 width < thresholdNumber lower by omega]

theorem intervalFlagGates_valid (width : ℕ) (lower upper : List Bool)
    (hLower : lower.length ≤ width) (hUpper : upper.length ≤ width) :
    ∀ g ∈ intervalFlagGates width lower upper, g.Valid := by
  have hL := comparePrefixGates_valid width 0 lower (by simpa)
  have hU := comparePrefixGates_valid width 0 upper (by simpa)
  intro g hg
  simp only [intervalFlagGates, List.mem_append, List.mem_map] at hg
  rcases hg with (h | ⟨k, hk, rfl⟩) | h
  · exact hL g h
  · exact relabel_valid _ (shiftComparisonScratch_injective ..) k (hU k hk)
  · have hFin : ∀ k ∈ ([.flip (2 * width),
      .toffoli (2 * width) (3 * width + 1) (3 * width + 2), .flip (2 * width)] : List ReversibleBitGate), k.Valid := by
      simp [Valid, show 2 * width ≠ 3 * width + 1 by omega,
        show 2 * width ≠ 3 * width + 2 by omega]
    exact hFin g h

theorem intervalFlagGates_length (width : ℕ) (lower upper : List Bool) :
    (intervalFlagGates width lower upper).length ≤ 4 * (lower.length + upper.length) + 3 := by
  have hL := comparePrefixGates_length width 0 lower
  have hU := comparePrefixGates_length width 0 upper
  simp only [intervalFlagGates, List.length_append, List.length_map, List.length_cons, List.length_nil]
  omega

theorem intervalFlagGates_wires (width : ℕ) (lower upper : List Bool)
    (hLower : lower.length ≤ width) (hUpper : upper.length ≤ width) :
    ∀ g ∈ intervalFlagGates width lower upper, ∀ i ∈ g.wires, i ≤ 3 * width + 2 := by
  have hL := comparePrefixGates_wires width 0 lower (by simpa)
  have hU := comparePrefixGates_wires width 0 upper (by simpa)
  have hRename (f : ℕ → ℕ) (g : ReversibleBitGate) : (g.relabel f).wires = g.wires.map f := by
    cases g <;> rfl
  intro g hg i hi
  simp only [intervalFlagGates, List.mem_append, List.mem_map] at hg
  rcases hg with (h | ⟨k, hk, rfl⟩) | h
  · have := hL g h i hi
    omega
  · rw [hRename] at hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    have := hU k hk j hj
    unfold shiftComparisonScratch
    split <;> omega
  · have hFin : ∀ k ∈ ([.flip (2 * width),
        .toffoli (2 * width) (3 * width + 1) (3 * width + 2), .flip (2 * width)] : List ReversibleBitGate),
        ∀ j ∈ k.wires, j ≤ 3 * width + 2 := by
      simp [wires]
      omega
    exact hFin g h i hi

/-- Uncomputing an interval flag restores all registers exactly when the selected action
leaves the ticket and comparison bits in place. This equation is the no-action case and
also supplies the reversal identity for the interval implementation. -/
theorem intervalFlagGates_uncompute (width : ℕ) (lower upper : List Bool)
    (hLower : lower.length ≤ width) (hUpper : upper.length ≤ width) (s : ℕ → Bool) :
    run (intervalFlagGates width lower upper).reverse (run (intervalFlagGates width lower upper) s) = s :=
  run_reverse_after _ _ (intervalFlagGates_valid width lower upper hLower hUpper)

end QSampVerif
