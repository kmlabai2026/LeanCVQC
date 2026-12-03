import Theorems.Lem_QSampVerif_RealComparator
import Theorems.Lem_QSampVerif_TicketIntervals
import Theorems.Lem_QSampVerif_NativeGateEncoding
import Theorems.Lem_QSampVerif_NativeRoutedLookupBasis
import Theorems.Thm_QSampVerif_runLayered_preserves_born_weight

set_option autoImplicit false

namespace QSampVerif.ReversibleBitGate

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- Exact native Clifford+T semantics of the placed reversible Boolean
comparison. Only the specified auxiliary wire is initialized. -/
theorem run_nativeCompileReal_basis {m n : ℕ} (w : Fin m ↪ Fin n) (zero spare : Fin n)
    (hz : ∀ i, w i ≠ zero) (ha : ∀ i, w i ≠ spare) (hza : zero ≠ spare)
    (gates : List ReversibleBitGate) (hRange : ∀ g ∈ gates, ∀ i ∈ g.wires, i < m)
    (hValid : ∀ g ∈ gates, g.Valid) (x : Qubits n) (hx : x zero = false) :
    runLayered (nativeLayeredWord (compileReal w zero spare gates)) (basisAmplitudes x) =
      basisAmplitudes (runPlaced w zero gates x) := by
  let word := compileReal w zero spare gates
  let y := runPlaced w zero gates x
  let ψ := runLayered (nativeLayeredWord word) (basisAmplitudes x)
  let xf : Qubits n → ℝ := fun z => if z = x then 1 else 0
  have hy : y zero = false := (runPlaced_outside w zero zero hz gates hRange x).trans hx
  have hNative : runLayered (nativeLayeredWord word) (fun z => (xf z : ℂ)) =
      fun z => (RealInstr.evalWord word xf z : ℂ) :=
    runLayered_nativeLayeredWord word (compileReal_distinct w zero spare hz ha hza gates hRange hValid) xf
  have hCast : (fun z => (xf z : ℂ)) = basisAmplitudes x := by
    funext z
    by_cases h : z = x <;> simp [xf, basisAmplitudes, h]
  rw [hCast] at hNative
  have hOne : ψ y = 1 := by
    change runLayered (nativeLayeredWord word) (basisAmplitudes x) y = 1
    rw [hNative]
    change (RealInstr.evalWord (compileReal w zero spare gates) xf y : ℂ) = 1
    have hRev : runPlaced w zero gates.reverse y = x :=
      runPlaced_reverse_after w zero gates hRange hValid x
    rw [compileReal_eval w zero spare hz ha hza gates hRange hValid xf y hy, hRev]
    simp [xf]
  have hSum : (∑ z, ‖ψ z‖ ^ 2) = 1 := by
    change (∑ z, ‖runLayered (nativeLayeredWord word) (basisAmplitudes x) z‖ ^ 2) = 1
    rw [runLayered_preserves_born_weight]
    have hAt (z : Qubits n) : ‖basisAmplitudes x z‖ ^ 2 = if z = x then (1 : ℝ) else 0 := by
      by_cases h : z = x <;> simp [basisAmplitudes, h]
    simp_rw [hAt]
    simp
  have hOther (z : Qubits n) (hz' : z ≠ y) : ψ z = 0 := by
    have hErase := Finset.sum_erase_add (Finset.univ : Finset (Qubits n))
      (fun v => ‖ψ v‖ ^ 2) (Finset.mem_univ y)
    rw [hSum, hOne, norm_one, one_pow] at hErase
    have hEraseZero : (∑ v ∈ (Finset.univ : Finset (Qubits n)).erase y, ‖ψ v‖ ^ 2) = 0 := by
      linarith
    have hLe := Finset.single_le_sum (fun v _ => sq_nonneg ‖ψ v‖)
      (Finset.mem_erase.mpr ⟨hz', Finset.mem_univ z⟩)
    rw [hEraseZero] at hLe
    have hZero : ‖ψ z‖ ^ 2 = 0 := le_antisymm hLe (sq_nonneg _)
    exact norm_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using hZero))
  funext z
  change ψ z = basisAmplitudes y z
  by_cases h : z = y
  · subst z
    simpa [basisAmplitudes] using hOne
  · simp [basisAmplitudes, h, hOther z h]

/-- The interval comparison records its answer without changing the ticket. -/
private theorem interval_preserves_ticket (width : ℕ) (lo hi : List Bool) (s : ℕ → Bool)
    (hLo : lo.length = width) (hHi : hi.length = width)
    (hClean : ∀ j, width ≤ j → j ≤ 3 * width + 2 → s j = false)
    (i : ℕ) (hiTicket : i < width) :
    run (intervalFlagGates width lo hi) s i = s i := by
  let low := run (comparePrefixGates width 0 lo) s
  let shift := shiftComparisonScratch width (width + 1)
  let high := run ((comparePrefixGates width 0 hi).map (relabel shift)) low
  have hLowClean (j : ℕ) (_ : 0 < j) (hj : j ≤ lo.length) : s (width + 0 + j) = false :=
    hClean _ (by omega) (by omega)
  have hLowPreserve (j : ℕ) (h : j ≤ width ∨ 2 * width < j) : low j = s j :=
    comparePrefixGates_preserves width 0 lo s (by omega) hLowClean j (by omega)
  have hShift : Function.Injective shift := by
    intro a b he
    change shiftComparisonScratch width (width + 1) a = shiftComparisonScratch width (width + 1) b at he
    simp only [shiftComparisonScratch] at he
    split_ifs at he <;> omega
  have hHighClean (j : ℕ) (_ : 0 < j) (hj : j ≤ hi.length) : (low ∘ shift) (width + 0 + j) = false := by
    change low (shift (width + 0 + j)) = false
    have hLoc : shift (width + 0 + j) = 2 * width + j + 1 := by
      simp only [shift, shiftComparisonScratch, if_neg (by omega : ¬width + 0 + j < width)]
      omega
    rw [hLoc, hLowPreserve _ (Or.inr (by omega))]
    exact hClean _ (by omega) (by omega)
  have hShiftI : shift i = i := by simp [shift, shiftComparisonScratch, hiTicket]
  have hHighI := congrFun (run_relabel shift hShift (comparePrefixGates width 0 hi) low) i
  change high (shift i) = run (comparePrefixGates width 0 hi) (low ∘ shift) i at hHighI
  rw [hShiftI, comparePrefixGates_preserves width 0 hi _ (by omega) hHighClean i (Or.inl (by omega)),
    Function.comp_apply, hShiftI] at hHighI
  rw [intervalFlagGates, run_append, run_append]
  change run _ high i = s i
  have hn₁ : i ≠ 2 * width := by omega
  have hn₂ : i ≠ 3 * width + 2 := by omega
  simp only [run, List.foldl_cons, List.foldl_nil, apply, Function.update_of_ne hn₁, Function.update_of_ne hn₂]
  exact hHighI.trans (hLowPreserve i (Or.inl hiTicket.le))

/-- A native half-open integer interval predicate on a little-endian fair
ticket. The extra high bit is a clean zero. -/
def nativeTicketInterval {n : ℕ} (bits lo hi : ℕ)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (zero spare : Fin n) : Layered n :=
  nativeLayeredWord (compileReal w zero spare
    (intervalFlagGates (bits + 1) (thresholdBits (bits + 1) lo) (thresholdBits (bits + 1) hi)))

theorem nativeTicketInterval_basis {n : ℕ} (bits lo hi : ℕ)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (zero spare : Fin n) (x : Qubits n)
    (hz : ∀ j, w j ≠ zero) (ha : ∀ j, w j ≠ spare) (hza : zero ≠ spare) (hZero : x zero = false)
    (loBound : lo ≤ 2 ^ bits) (hiBound : hi ≤ 2 ^ bits)
    (hHigh : restrictBasis w x bits = false)
    (hClean : ∀ j, bits + 1 ≤ j → j ≤ 3 * (bits + 1) + 2 → restrictBasis w x j = false) :
    ∃ y, runLayered (nativeTicketInterval bits lo hi w zero spare) (basisAmplitudes x) = basisAmplitudes y ∧
      y (w ⟨3 * (bits + 1) + 2, by omega⟩) =
        decide (lo ≤ ticketNumber (restrictBasis w x) 0 bits ∧ ticketNumber (restrictBasis w x) 0 bits < hi) ∧
      (∀ j : Fin (bits + 1), y (w ⟨j.val, by omega⟩) = x (w ⟨j.val, by omega⟩)) ∧
      (∀ j : Fin n, (∀ k, w k ≠ j) → y j = x j) := by
  let gates := intervalFlagGates (bits + 1) (thresholdBits (bits + 1) lo) (thresholdBits (bits + 1) hi)
  have hLo := thresholdBits_length (bits + 1) lo
  have hHi := thresholdBits_length (bits + 1) hi
  have hRange (g : ReversibleBitGate) (hg : g ∈ gates) (j : ℕ) (hj : j ∈ g.wires) :
      j < 3 * (bits + 1) + 3 := by
    have h := intervalFlagGates_wires (bits + 1) _ _ hLo.le hHi.le g hg j hj
    omega
  have hValid : ∀ g ∈ gates, g.Valid := intervalFlagGates_valid (bits + 1) _ _ hLo.le hHi.le
  refine ⟨runPlaced w zero gates x, run_nativeCompileReal_basis w zero spare hz ha hza gates hRange hValid x hZero, ?_, ?_, ?_⟩
  · have h := runPlaced_intervalFlag (bits + 1) (thresholdBits (bits + 1) lo) (thresholdBits (bits + 1) hi) w zero x
      hLo hHi (fun j jlo jhi => hClean j jlo jhi)
    have hPow : 2 ^ bits < 2 ^ (bits + 1) := by
      rw [pow_succ]
      have hp : 0 < (2 : ℕ) ^ bits := by positivity
      omega
    rw [thresholdNumber_thresholdBits _ _ (loBound.trans_lt hPow), thresholdNumber_thresholdBits _ _ (hiBound.trans_lt hPow),
      ticketNumber_high_zero _ _ _ (by simp only [Nat.zero_add]; exact hHigh)] at h
    exact h
  · intro j
    have hPlaced := congrFun (runPlaced_restrict w zero gates hRange x) j.val
    have hLocal := interval_preserves_ticket (bits + 1) _ _ (restrictBasis w x) hLo hHi hClean j.val j.isLt
    rw [hLocal] at hPlaced
    simpa only [restrictBasis, dif_pos (show j.val < 3 * (bits + 1) + 3 by omega)] using hPlaced
  · intro j hj
    exact runPlaced_outside w zero j hj gates hRange x


theorem nativeTicketInterval_valid {n : ℕ} (bits lo hi : ℕ)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (zero spare : Fin n) :
    ∀ l ∈ nativeTicketInterval bits lo hi w zero spare, LayerOk l :=
  nativeLayeredWord_valid _

theorem nativeTicketInterval_numInstr_le {n : ℕ} (bits lo hi : ℕ)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (zero spare : Fin n) :
    numInstr (nativeTicketInterval bits lo hi w zero spare) ≤ 1050 * (8 * (bits + 1) + 3) := by
  let gates := intervalFlagGates (bits + 1) (thresholdBits (bits + 1) lo) (thresholdBits (bits + 1) hi)
  have hWord := compileReal_length w zero spare gates
  have hSize : gates.length ≤ 8 * (bits + 1) + 3 := by
    have h := intervalFlagGates_length (bits + 1) (thresholdBits (bits + 1) lo) (thresholdBits (bits + 1) hi)
    rw [thresholdBits_length, thresholdBits_length] at h
    change gates.length ≤ _ at h
    omega
  have hNative := nativeLayeredWord_numInstr (compileReal w zero spare gates)
  change numInstr (nativeLayeredWord (compileReal w zero spare gates)) ≤ _
  omega

end QSampVerif.ReversibleBitGate
