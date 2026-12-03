import Theorems.Lem_QSampVerif_NativeFixedTranscript

set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

noncomputable section

/-- On a fixed private tape, the report path determines both the sent
messages and the unnormalized state. Later messages may depend on every
earlier report. -/
def adaptivePath (P : Prover) (next : Transcript → Str) :
    (i k : ℕ) → Path P i k → Transcript → QState P.n → Transcript × QState P.n
  | _, 0, _, tr, ψ => (tr, ψ)
  | i, k + 1, (a, rest), tr, ψ =>
    let message := next tr
    let s := P.steps[i]?
    adaptivePath P next (i + 1) k rest (tr ++ [(message, reply s a)]) (response s message ψ a)

def adaptiveParty (next : Transcript → Str) (decision : Transcript → Option Str) : ClassicalParty where
  coins := fun _ => 0
  msg := fun tr _ => next tr
  out := decision

/-- Finite path expansion for a deterministic verifier on a fixed tape.
The report-dependent MBQC key and command updates use the original
transcript at every branch. -/
theorem runFrom_eq_adaptivePaths (P : Prover) (next : Transcript → Str) (decision : Transcript → Option Str)
    (z : Option Str) (i k : ℕ) (tr : Transcript) (ψ : QState P.n) :
    runFrom (adaptiveParty next decision) P z i k tr ψ =
      ∑ a : Path P i k, let leaf := adaptivePath P next i k a tr ψ
        if decision leaf.1 = z then bornWeight leaf.2 else 0 := by
  induction k generalizing i tr ψ with
  | zero =>
    change bornWeight ψ * (if decision tr = z then 1 else 0) =
      ∑ _ : Unit, if decision tr = z then bornWeight ψ else 0
    by_cases h : decision tr = z <;> simp [h]
  | succ k ih =>
    let f (s : Option (RoundStep P.n)) (a : Outcome s) :=
      runFrom (adaptiveParty next decision) P z (i + 1) k
        (tr ++ [(next tr, reply s a)]) (response s (next tr) ψ a)
    have hFirst : runFrom (adaptiveParty next decision) P z i (k + 1) tr ψ =
        ∑ a : Outcome P.steps[i]?, f P.steps[i]? a := by
      simp only [runFrom, adaptiveParty, pow_zero, inv_one, one_mul]
      generalize h : P.steps[i]? = s
      cases s with
      | none =>
        let u : Outcome (none : Option (RoundStep P.n)) := ()
        change (∑ _ : Qubits 0, f none u) = ∑ a : Outcome (none : Option (RoundStep P.n)), f none a
        have hCoin : (∑ _ : Qubits 0, f none u) = f none u := by simp
        rw [hCoin, Finset.sum_eq_single u]
        · intro a _ ha
          exact False.elim (ha (Subsingleton.elim (α := Unit) a u))
        · simp
      | some step =>
        change (∑ _ : Qubits 0, ∑ a : Outcome (some step), f (some step) a) =
          ∑ a : Outcome (some step), f (some step) a
        simp
    rw [hFirst]
    change _ = ∑ a : Outcome P.steps[i]? × Path P (i + 1) k, _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    exact ih (i + 1) _ _

/-- A contingent rejection can be omitted from the overall probability
as soon as each corresponding physical report path has zero branch mass. -/
theorem runFrom_ignore_zeroPaths (P : Prover) (next : Transcript → Str)
    (decision baseline : Transcript → Option Str) (z : Option Str)
    (i k : ℕ) (tr : Transcript) (ψ : QState P.n)
    (hZero : ∀ a : Path P i k, let leaf := adaptivePath P next i k a tr ψ
      decision leaf.1 ≠ baseline leaf.1 → leaf.2 = 0) :
    runFrom (adaptiveParty next decision) P z i k tr ψ =
      runFrom (adaptiveParty next baseline) P z i k tr ψ := by
  rw [runFrom_eq_adaptivePaths, runFrom_eq_adaptivePaths]
  apply Finset.sum_congr rfl
  intro a _
  let leaf := adaptivePath P next i k a tr ψ
  by_cases heq : decision leaf.1 = baseline leaf.1
  · change (if decision leaf.1 = z then _ else _) = (if baseline leaf.1 = z then _ else _)
    rw [heq]
  · change (if decision leaf.1 = z then bornWeight leaf.2 else _) =
      (if baseline leaf.1 = z then bornWeight leaf.2 else _)
    rw [hZero a heq]
    simp [bornWeight]

/-- Split a fixed-tape adaptive experiment at an actual round boundary,
passing the original transcript and projected vector to each continuation. -/
theorem runFrom_adaptive_splice (P : Prover) (next : Transcript → Str) (decision : Transcript → Option Str)
    (z : Option Str) (start count remaining : ℕ) (history : Transcript) (ψ : QState P.n) :
    runFrom (adaptiveParty next decision) P z start (count+remaining) history ψ =
      ∑ path : Path P start count,
        let leaf := adaptivePath P next start count path history ψ
        runFrom (adaptiveParty next decision) P z (start+count) remaining leaf.1 leaf.2 := by
  induction count generalizing start history ψ with
  | zero =>
    change _ = ∑ _ : Unit, runFrom (adaptiveParty next decision) P z start remaining history ψ
    simp
  | succ k ih =>
    let cont (s : Option (RoundStep P.n)) (a : Outcome s) :=
      runFrom (adaptiveParty next decision) P z (start+1) (k+remaining)
        (history++[(next history,reply s a)]) (response s (next history) ψ a)
    have hFirst : runFrom (adaptiveParty next decision) P z start ((k+1)+remaining) history ψ =
        ∑ a : Outcome P.steps[start]?, cont P.steps[start]? a := by
      rw [Nat.succ_add]
      simp only [runFrom,adaptiveParty,pow_zero,inv_one,one_mul]
      generalize h : P.steps[start]? = s
      cases s with
      | none =>
        change (∑ _ : Qubits 0, cont none ()) = ∑ _ : Unit, cont none ()
        simp
      | some s =>
        change (∑ _ : Qubits 0, ∑ a : Outcome (some s), cont (some s) a) =
          ∑ a : Outcome (some s), cont (some s) a
        simp
    rw [hFirst]
    change _ = ∑ a : Outcome P.steps[start]? × Path P (start+1) k, _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    simpa only [cont,adaptivePath,show start+1+k = start+(k+1) by omega] using
      ih (start+1) (history++[(next history,reply P.steps[start]? a)]) (response P.steps[start]? (next history) ψ a)

end

end QSampVerif.NativeFixedTranscript
