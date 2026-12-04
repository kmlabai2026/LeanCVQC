import Theorems.Lem_QSampVerif_NativeSourceSparseReplay
import Theorems.Lem_QSampVerif_NativeSourceScheduledTerminalPayoff
import Theorems.Lem_QSampVerif_NativeSourceStoppedCounterPayoff
import Theorems.Lem_QSampVerif_NativeSourceTestCoinAverage

set_option autoImplicit false
set_option maxRecDepth 11800
set_option maxHeartbeats 4400000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval SourceMarkNativeTicket
open scoped Classical BigOperators

/-- A fixed selected family at each retained marked slot gives its
exact positive sparse-chart mass and fixed failure weight. -/
theorem NativeSourceHistoryInputs.familyPayoff_eq_sparse {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (x : NativeSourceHistoryInputs rounds modes.length bits)
    (A : Finset (Fin modes.length)) (family : ↥A → SourceDefectFamily)
    (hSlot : ∀ i : Fin modes.length,
      (match x.tape.substitution d i.val with
      | .paired f => (expectedBadSide right (some f)).toNat
      | _ => 0) = if h : i ∈ A then (expectedBadSide right (some (family ⟨i,h⟩))).toNat else 0)
    (s : ℝ) :
    let K := modes.length
    let pay (c : SourceCounters rounds K d) := if rspMarkedAccepted C₀ K d c.keeps.val c.tests.val c.wins.val c.aborted then
      Real.exp (s*c.failures.val) else 0
    let ψ := nativeArenaHistoryKet (x.sparseStep S reference right P C₀ d κ L modes code clip anchor (x.retain S C₀ κ L d modes))
      (zeroState P.n) rounds
    nativeSourceHistoryCounterPayoff S reference right P C₀ d κ L modes code clip anchor pay x =
      Real.exp (s*nativeMarkedFamilyFailures A family right) *
        ∑ p : NativeArenaHistory (ScheduledHistoryReport P) rounds,
          let c := x.counters S right (sourceFirstDecoder code) C₀ d κ L clip modes p
          if rspMarkedAccepted C₀ K d c.keeps.val c.tests.val c.wins.val c.aborted then bornWeight (ψ p) else 0 := by
  intro K pay ψ
  let seed := fun t => rspAttemptCoinsAt S κ L bits t x.original
  let expected := x.expected S right C₀ d κ L modes
  let decode := sourceFirstDecoder code
  let F (c : SourceCounters rounds K d) := rspMarkedAccepted C₀ K d c.keeps.val c.tests.val c.wins.val c.aborted
  have hSide (i : ℕ) (hi : i < rounds) (f : SourceDefectFamily)
      (hc : rspIndexedChoice C₀ K d seed i = true) (_ : rspIndexedMarkedKept C₀ K d seed i < K)
      (hf : x.tape.substitution d (rspIndexedMarkedKept C₀ K d seed i) = .paired f) :
      expected i = expectedBadSide right (some f) := by
    unfold expected NativeSourceHistoryInputs.expected
    rw [dif_pos hi]
    change markedPolicyRecord right (rspIndexedMarkedPolicy C₀ d modes seed x.tape i) 2 = _
    unfold rspIndexedMarkedPolicy
    rw [if_pos hc,hf]
    rfl
  let count (p : NativeArenaHistory (ScheduledHistoryReport P) rounds) :=
    x.counters S right decode C₀ d κ L clip modes p
  let full := nativeArenaHistoryKet (x.step S reference right P C₀ d κ L modes code clip anchor) (zeroState P.n) rounds
  have hBorn (p : NativeArenaHistory (ScheduledHistoryReport P) rounds) : bornWeight (full p) = bornWeight (ψ p) := by
    have h := x.history_eq_sparse S reference right P C₀ d κ L modes code clip anchor (x.retain S C₀ κ L d modes)
      (fun j _ => x.retain_false_policy S C₀ κ L d modes j) rounds le_rfl p
    exact (congrArg bornWeight h).trans (bornWeight_onRegister _ _)
  have hPay (p : NativeArenaHistory (ScheduledHistoryReport P) rounds) : pay (count p) =
      if F (count p) then Real.exp (s*nativeMarkedFamilyFailures A family right) else 0 := by
    let reply := scheduledHistoryReplies clip p
    let bad := scheduledHistoryBad p
    have hAccept := rspIndexedMarkedCounters_accept decode C₀ d modes seed reply x.tape bad expected rounds
    change F (count p) = _ at hAccept
    unfold pay
    change (if F (count p) then Real.exp (s*(count p).failures.val) else 0) = _
    rw [hAccept]
    exact nativeSourceCounter_payoff_of_slots decode C₀ d rounds modes seed reply x.tape bad expected right s
      A family hSlot hSide
  change (∑ p : NativeArenaHistory (ScheduledHistoryReport P) rounds, pay (count p)*bornWeight (full p)) =
    Real.exp (s*nativeMarkedFamilyFailures A family right) *
      ∑ p : NativeArenaHistory (ScheduledHistoryReport P) rounds, if F (count p) then bornWeight (ψ p) else 0
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [hPay p,hBorn p]
  split <;> simp

/-- The original stopped cutoff computes the selected-family failure
weight and includes the exact accepted mass on the retained chart. -/
theorem NativeSourceHistoryInputs.stoppedPayoff_eq_sparse {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (x : NativeSourceHistoryInputs rounds modes.length bits)
    (A : Finset (Fin modes.length)) (hA : A.card = d) (family : ↥A → SourceDefectFamily)
    (hMarks : ∀ i, x.tape.marks i = decide (i ∈ A)) (hFamily : ∀ i : ↥A, x.tape.families i.val = some (family i)) (s : ℝ) :
    let K := modes.length
    let pay (c : SourceCounters rounds K d) := if rspMarkedAccepted C₀ K d c.keeps.val c.tests.val c.wins.val c.aborted then
      Real.exp (s*c.failures.val) else 0
    let ψ := nativeArenaHistoryKet (x.sparseStep S reference right P C₀ d κ L modes code clip anchor (x.retain S C₀ κ L d modes))
      (zeroState P.n) rounds
    nativeSourceHistoryCounterPayoff S reference right P C₀ d κ L modes code clip anchor pay x =
      Real.exp (s*nativeMarkedFamilyFailures A family right) *
        ∑ p : NativeArenaHistory (ScheduledHistoryReport P) rounds,
          let c := x.counters S right (sourceFirstDecoder code) C₀ d κ L clip modes p
          if rspMarkedAccepted C₀ K d c.keeps.val c.tests.val c.wins.val c.aborted then bornWeight (ψ p) else 0 :=
  x.familyPayoff_eq_sparse S reference right P C₀ d κ L modes code clip anchor A family
    (nativeSourceStoppedCounter_slot A hA family x.tape right hMarks hFamily) s

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
