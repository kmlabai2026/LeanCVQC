import Definitions.QSampVerif_ReversibleComparison
import Theorems.Lem_QSampVerif_DyadicTickets

set_option autoImplicit false

namespace QSampVerif

/-- Encode a fixed-width integer threshold in little-endian order. -/
def thresholdBits (width number : ℕ) : List Bool :=
  List.ofFn (fun i : Fin width => number.testBit i)

@[simp] theorem thresholdBits_length (width number : ℕ) :
    (thresholdBits width number).length = width := List.length_ofFn

theorem thresholdNumber_thresholdBits (width number : ℕ) (hNumber : number < 2 ^ width) :
    thresholdNumber (thresholdBits width number) = number := by
  induction width generalizing number with
  | zero =>
    have h : number = 0 := by simpa using hNumber
    subst number
    rfl
  | succ width ih =>
    have hDiv : number / 2 < 2 ^ width :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using hNumber)
    have hBit : (number.testBit 0).toNat = number % 2 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      simp only [pow_zero, Nat.div_one]
      obtain h | h := Nat.mod_two_eq_zero_or_one number <;> simp [h]
    rw [thresholdBits, List.ofFn_succ, thresholdNumber]
    change (number.testBit 0).toNat +
      2 * thresholdNumber (List.ofFn fun i : Fin width => number.testBit (i + 1)) = number
    simp_rw [← Nat.testBit_div_two]
    rw [← thresholdBits, ih _ hDiv, hBit, Nat.mod_add_div]

theorem ticketNumber_list_ofFn (s : ℕ → Bool) (start width : ℕ) :
    ticketNumber s start width = thresholdNumber (List.ofFn fun i : Fin width => s (start + i)) := by
  induction width generalizing start with
  | zero => rfl
  | succ width ih =>
    rw [List.ofFn_succ, ticketNumber, thresholdNumber, ih]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
    have hIndex (i : Fin width) : start + 1 + (i : ℕ) = start + ((i : ℕ) + 1) := by omega
    simp only [hIndex]

theorem ticketNumber_lt (s : ℕ → Bool) (start width : ℕ) :
    ticketNumber s start width < 2 ^ width := by
  induction width generalizing start with
  | zero => simp [ticketNumber]
  | succ width ih =>
    rw [ticketNumber, pow_succ]
    have hTail := ih (start + 1)
    cases s start <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem ticketNumber_succ_width (s : ℕ → Bool) (start width : ℕ) :
    ticketNumber s start (width + 1) =
      ticketNumber s start width + 2 ^ width * (s (start + width)).toNat := by
  induction width generalizing start with
  | zero => simp [ticketNumber]
  | succ width ih =>
    change (s start).toNat + 2 * ticketNumber s (start + 1) (width + 1) =
      (s start).toNat + 2 * ticketNumber s (start + 1) width +
        2 ^ (width + 1) * (s (start + (width + 1))).toNat
    rw [ih, pow_succ]
    rw [show start + 1 + width = start + (width + 1) by omega]
    ring

theorem ticketNumber_high_zero (s : ℕ → Bool) (start width : ℕ)
    (h : s (start + width) = false) :
    ticketNumber s start (width + 1) = ticketNumber s start width := by
  simp [ticketNumber_succ_width, h]

/-- Decode a list of bits given as a basis assignment. -/
def ticketOfBits (width : ℕ) (x : Fin width → Bool) : Fin (2 ^ width) :=
  let s (i : ℕ) := if h : i < width then x ⟨i, h⟩ else false
  ⟨ticketNumber s 0 width, ticketNumber_lt s 0 width⟩

theorem ticketOfBits_val (width : ℕ) (x : Fin width → Bool) :
    (ticketOfBits width x).val = thresholdNumber (List.ofFn x) := by
  simp only [ticketOfBits, ticketNumber_list_ofFn, Nat.zero_add, Fin.isLt, dif_pos]

theorem ticketOfBits_restrict (width : ℕ) (s : ℕ → Bool) :
    (ticketOfBits width (fun i => s i)).val = ticketNumber s 0 width := by
  rw [ticketOfBits_val, ticketNumber_list_ofFn]
  simp only [Nat.zero_add]

theorem ticketOfBits_testBit (width : ℕ) (t : Fin (2 ^ width)) :
    ticketOfBits width (fun i => t.val.testBit i) = t := by
  apply Fin.ext
  rw [ticketOfBits_val]
  exact thresholdNumber_thresholdBits width t.val t.isLt

/-- Every basis assignment corresponds to one integer ticket, and vice versa. -/
def ticketEquiv (width : ℕ) : (Fin width → Bool) ≃ Fin (2 ^ width) where
  toFun := ticketOfBits width
  invFun t i := t.val.testBit i
  right_inv := ticketOfBits_testBit width
  left_inv x := by
    have hBijective : Function.Bijective (ticketOfBits width) :=
      (Fintype.bijective_iff_surjective_and_card _).mpr
        ⟨fun t => ⟨_, ticketOfBits_testBit width t⟩, by simp⟩
    exact hBijective.1 (ticketOfBits_testBit width (ticketOfBits width x))

namespace DyadicTickets

/-- The sum of sizes strictly before the specified endpoint. -/
def prefixSize {n : ℕ} (size : Fin n → ℕ) (j : ℕ) : ℕ :=
  ∑ i : Fin n, if i.val < j then size i else 0

@[simp] theorem prefixSize_zero {n : ℕ} (size : Fin n → ℕ) : prefixSize size 0 = 0 := by
  simp [prefixSize]

@[simp] theorem prefixSize_all {n : ℕ} (size : Fin n → ℕ) :
    prefixSize size n = ∑ i, size i := by
  simp [prefixSize]

theorem prefixSize_mono {n : ℕ} (size : Fin n → ℕ) : Monotone (prefixSize size) := by
  intro j k hjk
  apply Finset.sum_le_sum
  intro i _
  by_cases h : i.val < j
  · rw [if_pos h, if_pos (h.trans_le hjk)]
  · simp [h]

theorem prefixSize_succ {n : ℕ} (size : Fin n → ℕ) (i : Fin n) :
    prefixSize size (i.val + 1) = prefixSize size i.val + size i := by
  simp only [prefixSize]
  calc
    _ = ∑ j : Fin n, ((if j.val < i.val then size j else 0) +
        (if j = i then size j else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      rcases lt_trichotomy j.val i.val with h | h | h
      · have hNe : j ≠ i := fun e => h.ne (congrArg Fin.val e)
        simp [h, hNe, h.trans (Nat.lt_succ_self i.val)]
      · have hEq : j = i := Fin.ext h
        subst j
        simp
      · have hNe : j ≠ i := fun e => h.ne' (congrArg Fin.val e)
        simp [h.not_gt, hNe, (Nat.succ_le_of_lt h).not_gt]
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp

/-- The inclusive lower endpoint for one of the six intervals. -/
def lower (bits : ℕ) (i : Fin 6) : ℕ := prefixSize (sizes bits) i.val

/-- The exclusive upper endpoint for one of the six intervals. -/
def upper (bits : ℕ) (i : Fin 6) : ℕ := prefixSize (sizes bits) (i.val + 1)

theorem upper_eq_lower_add (bits : ℕ) (i : Fin 6) :
    upper bits i = lower bits i + sizes bits i := prefixSize_succ (sizes bits) i

theorem upper_le (bits : ℕ) (hbits : 1 ≤ bits) (i : Fin 6) :
    upper bits i ≤ 2 ^ bits := by
  have h := prefixSize_mono (sizes bits) (Nat.succ_le_of_lt i.isLt)
  simpa [upper, sizes_sum bits hbits] using h

/-- An extra high bit represents the exclusive endpoint of the last interval. -/
def lowerBits (bits : ℕ) (i : Fin 6) : List Bool := thresholdBits (bits + 1) (lower bits i)

/-- An extra high bit represents the exclusive endpoint of the last interval. -/
def upperBits (bits : ℕ) (i : Fin 6) : List Bool := thresholdBits (bits + 1) (upper bits i)

@[simp] theorem lowerBits_length (bits : ℕ) (i : Fin 6) :
    (lowerBits bits i).length = bits + 1 := thresholdBits_length _ _

@[simp] theorem upperBits_length (bits : ℕ) (i : Fin 6) :
    (upperBits bits i).length = bits + 1 := thresholdBits_length _ _

@[simp] theorem thresholdNumber_upperBits (bits : ℕ) (hbits : 1 ≤ bits) (i : Fin 6) :
    thresholdNumber (upperBits bits i) = upper bits i := by
  apply thresholdNumber_thresholdBits
  have h := upper_le bits hbits i
  have hPos := Nat.two_pow_pos bits
  rw [pow_succ]
  omega

@[simp] theorem thresholdNumber_lowerBits (bits : ℕ) (hbits : 1 ≤ bits) (i : Fin 6) :
    thresholdNumber (lowerBits bits i) = lower bits i := by
  apply thresholdNumber_thresholdBits
  have h := upper_le bits hbits i
  rw [upper_eq_lower_add] at h
  have hPos := Nat.two_pow_pos bits
  rw [pow_succ]
  omega

/-- The half-open interval selecting branch `i`. -/
def inInterval (bits : ℕ) (i : Fin 6) (ticket : ℕ) : Prop :=
  lower bits i ≤ ticket ∧ ticket < upper bits i

instance (bits : ℕ) (i : Fin 6) (ticket : ℕ) : Decidable (inInterval bits i ticket) :=
  inferInstanceAs (Decidable (lower bits i ≤ ticket ∧ ticket < upper bits i))

private theorem exists_end (bits : ℕ) (hbits : 1 ≤ bits) (t : Fin (2 ^ bits)) :
    ∃ j, t.val < prefixSize (sizes bits) j := by
  refine ⟨6, ?_⟩
  rw [prefixSize_all, sizes_sum bits hbits]
  exact t.isLt

private theorem first_end_bounds (bits : ℕ) (hbits : 1 ≤ bits) (t : Fin (2 ^ bits)) :
    0 < Nat.find (exists_end bits hbits t) ∧ Nat.find (exists_end bits hbits t) ≤ 6 := by
  constructor
  · have h := Nat.find_spec (exists_end bits hbits t)
    by_contra! hZero
    have hEq : Nat.find (exists_end bits hbits t) = 0 := by omega
    rw [hEq, prefixSize_zero] at h
    omega
  · apply Nat.find_min'
    rw [prefixSize_all, sizes_sum bits hbits]
    exact t.isLt

/-- The unique branch at a ticket, found by the first endpoint above the ticket. -/
def interval (bits : ℕ) (hbits : 1 ≤ bits) (t : Fin (2 ^ bits)) : Fin 6 :=
  ⟨Nat.find (exists_end bits hbits t) - 1, by
    have h := first_end_bounds bits hbits t
    omega⟩

theorem interval_spec (bits : ℕ) (hbits : 1 ≤ bits) (t : Fin (2 ^ bits)) :
    inInterval bits (interval bits hbits t) t.val := by
  have hPos := (first_end_bounds bits hbits t).1
  change prefixSize (sizes bits) (Nat.find (exists_end bits hbits t) - 1) ≤ t.val ∧
    t.val < prefixSize (sizes bits) (Nat.find (exists_end bits hbits t) - 1 + 1)
  rw [Nat.sub_add_cancel hPos]
  exact ⟨Nat.le_of_not_gt (Nat.find_min (exists_end bits hbits t) (by omega)),
    Nat.find_spec (exists_end bits hbits t)⟩

theorem inInterval_unique {bits ticket : ℕ} {i j : Fin 6}
    (hi : inInterval bits i ticket) (hj : inInterval bits j ticket) : i = j := by
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h | h | h
  · have hEnd : upper bits i ≤ lower bits j :=
      prefixSize_mono (sizes bits) (Nat.succ_le_of_lt h)
    exact (hi.2.not_ge (hEnd.trans hj.1)).elim
  · exact h
  · have hEnd : upper bits j ≤ lower bits i :=
      prefixSize_mono (sizes bits) (Nat.succ_le_of_lt h)
    exact (hj.2.not_ge (hEnd.trans hi.1)).elim

theorem interval_eq_iff (bits : ℕ) (hbits : 1 ≤ bits) (t : Fin (2 ^ bits)) (i : Fin 6) :
    interval bits hbits t = i ↔ inInterval bits i t.val := by
  constructor
  · rintro rfl
    exact interval_spec bits hbits t
  · exact inInterval_unique (interval_spec bits hbits t)

theorem existsUnique_interval (bits : ℕ) (hbits : 1 ≤ bits) (t : Fin (2 ^ bits)) :
    ∃! i : Fin 6, inInterval bits i t.val :=
  ⟨interval bits hbits t, interval_spec bits hbits t,
    fun _ hi => inInterval_unique hi (interval_spec bits hbits t)⟩

/-- The finite set of tickets selecting one branch. -/
def tickets (bits : ℕ) (i : Fin 6) : Finset (Fin (2 ^ bits)) :=
  Finset.univ.filter (fun t => inInterval bits i t.val)

@[simp] theorem mem_tickets {bits : ℕ} {i : Fin 6} {t : Fin (2 ^ bits)} :
    t ∈ tickets bits i ↔ inInterval bits i t.val := by simp [tickets]

theorem tickets_card (bits : ℕ) (hbits : 1 ≤ bits) (i : Fin 6) :
    (tickets bits i).card = sizes bits i := by
  have hCard : (tickets bits i).card = (Finset.Ico (lower bits i) (upper bits i)).card := by
    apply Finset.card_bij (fun t _ => t.val)
    · intro t ht
      exact Finset.mem_Ico.mpr (mem_tickets.mp ht)
    · intro t _ u _ h
      exact Fin.ext h
    · intro n hn
      have h := Finset.mem_Ico.mp hn
      exact ⟨⟨n, h.2.trans_le (upper_le bits hbits i)⟩, mem_tickets.mpr h, rfl⟩
  rw [hCard, Nat.card_Ico, upper_eq_lower_add, Nat.add_sub_cancel_left]

/-- Group the ticket sum by selected branch, with the exact multiplicity of each branch. -/
theorem sum_interval {E : Type*} [AddCommMonoid E] (bits : ℕ) (hbits : 1 ≤ bits)
    (f : Fin 6 → E) :
    (∑ t : Fin (2 ^ bits), f (interval bits hbits t)) = ∑ i, sizes bits i • f i := by
  rw [← Finset.sum_fiberwise Finset.univ (interval bits hbits)
    (fun t => f (interval bits hbits t))]
  apply Finset.sum_congr rfl
  intro i _
  have hFiber : (Finset.univ.filter fun t => interval bits hbits t = i) = tickets bits i := by
    ext t
    simp [interval_eq_iff]
  rw [hFiber, ← tickets_card bits hbits i, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro t ht
  rw [(interval_eq_iff bits hbits t i).mpr (mem_tickets.mp ht)]

/-- Group the sum over qubit basis assignments by selected branch. -/
theorem sum_interval_bits {E : Type*} [AddCommMonoid E] (bits : ℕ) (hbits : 1 ≤ bits)
    (f : Fin 6 → E) :
    (∑ x : Fin bits → Bool, f (interval bits hbits (ticketOfBits bits x))) =
      ∑ i, sizes bits i • f i := by
  calc
    _ = ∑ t : Fin (2 ^ bits), f (interval bits hbits t) :=
      Fintype.sum_equiv (ticketEquiv bits) _ _ (fun _ => rfl)
    _ = _ := sum_interval bits hbits f

/-- The reversible interval flag uses one clean high ticket bit and decodes the
half-open interval of the original ticket. -/
theorem intervalFlagGates_ticket_result (bits : ℕ) (hbits : 1 ≤ bits) (i : Fin 6)
    (s : ℕ → Bool) (hHigh : s bits = false)
    (hClean : ∀ j, bits + 1 ≤ j → j ≤ 3 * (bits + 1) + 2 → s j = false) :
    ReversibleBitGate.run (intervalFlagGates (bits + 1) (lowerBits bits i) (upperBits bits i)) s
      (3 * (bits + 1) + 2) = decide (inInterval bits i (ticketNumber s 0 bits)) := by
  rw [intervalFlagGates_result _ _ _ _ (lowerBits_length bits i) (upperBits_length bits i) hClean,
    thresholdNumber_lowerBits bits hbits i, thresholdNumber_upperBits bits hbits i,
    ticketNumber_high_zero s 0 bits (by simpa using hHigh)]
  rfl

end DyadicTickets

end QSampVerif
