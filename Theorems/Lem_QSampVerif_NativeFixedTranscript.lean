import Theorems.Lem_QSampVerif_InteractionProbabilities

set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity

abbrev Transcript := List (Str × Str)

/-- Outcome coordinates before a fixed verifier round. A missing prover
step has exactly one empty reply and leaves the state unchanged. -/
def Outcome {n : ℕ} : Option (RoundStep n) → Type
  | none => Unit
  | some s => Qubits s.outW.length

instance {n : ℕ} (s : Option (RoundStep n)) : Fintype (Outcome s) := by
  cases s with
  | none => exact inferInstanceAs (Fintype Unit)
  | some s => exact inferInstanceAs (Fintype (Qubits s.outW.length))

def reply {n : ℕ} : (s : Option (RoundStep n)) → Outcome s → Str
  | none => fun _ => []
  | some _ => List.ofFn

noncomputable def response {n : ℕ} : (s : Option (RoundStep n)) → Str → QState n → Outcome s → QState n
  | none => fun _ ψ _ => ψ
  | some s => fun msg ψ a => project s.outW a (runLayered s.circ (loadX s.inW (padEnc msg) ψ))

def Path (P : Prover) : ℕ → ℕ → Type
  | _, 0 => Unit
  | i, k + 1 => Outcome P.steps[i]? × Path P (i + 1) k

instance (P : Prover) (i k : ℕ) : Fintype (Path P i k) := by
  induction k generalizing i with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ k ih =>
    letI := ih (i + 1)
    exact inferInstanceAs (Fintype (Outcome P.steps[i]? × Path P (i + 1) k))

/-- The exact projected state of an ordered report branch for a fixed sequence
of verifier messages. No outcome probability is normalized along the path. -/
noncomputable def pathState (P : Prover) (message : ℕ → Str) :
    (i k : ℕ) → Path P i k → QState P.n → QState P.n
  | _, 0, _, ψ => ψ
  | i, k + 1, (a, tail), ψ =>
    pathState P message (i + 1) k tail (response P.steps[i]? (message i) ψ a)

/-- The original raw report record, in chronological order. -/
def pathTranscript (P : Prover) (message : ℕ → Str) : (i k : ℕ) → Path P i k → Transcript
  | _, 0, _ => []
  | i, k + 1, (a, tail) => (message i, reply P.steps[i]? a) :: pathTranscript P message (i + 1) k tail

theorem pathTranscript_length (P : Prover) (message : ℕ → Str) (i k : ℕ) (path : Path P i k) :
    (pathTranscript P message i k path).length = k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rcases path with ⟨a, tail⟩; simp [pathTranscript, ih]

/-- Fixed private verifier randomness is part of the message and decision
functions. No additional coins are drawn by this conditional transcript law. -/
def party (next : Transcript → Str) (accept : Transcript → Bool) : ClassicalParty where
  coins := fun _ => 0
  msg := fun tr _ => next tr
  out := fun tr => some [accept tr]

private theorem zero_coin_sum (w : ℝ) : (∑ _ : Qubits 0, w) = w := by simp

/-- Up to a round cutoff where the private tape determines the outgoing
messages, the actual quantum interaction is exactly the sum over its
projected raw-report paths, with the original terminal decision on each. -/
theorem runFrom_eq_paths (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool)
    (message : ℕ → Str) (cutoff : ℕ)
    (hFixed : ∀ tr : Transcript, tr.length < cutoff → next tr = message tr.length)
    (i k : ℕ) (tr : Transcript) (hLen : tr.length = i) (hCut : i + k ≤ cutoff)
    (ψ : QState P.n) :
    runFrom (party next accept) P (some [true]) i k tr ψ =
      ∑ a : Path P i k, if accept (tr ++ pathTranscript P message i k a) then
        bornWeight (pathState P message i k a ψ) else 0 := by
  induction k generalizing i tr ψ with
  | zero =>
    change (bornWeight ψ * (if (some [accept tr] : Option Str) = some [true] then 1 else 0)) =
      ∑ _ : Unit, if accept (tr ++ []) then bornWeight ψ else 0
    by_cases h : accept tr <;> simp [h]
  | succ k ih =>
    have hNext : next tr = message i := (hFixed tr (by omega)).trans (congrArg message hLen)
    let f (msg raw : Str) (φ : QState P.n) :=
      runFrom (party next accept) P (some [true]) (i + 1) k (tr ++ [(msg, raw)]) φ
    change ((2 : ℝ) ^ (0 : ℕ))⁻¹ * (∑ _ : Qubits 0, match P.steps[i]? with
      | none => f (next tr) [] ψ
      | some s => ∑ a : Qubits s.outW.length, f (next tr) (List.ofFn a)
          (project s.outW a (runLayered s.circ (loadX s.inW (padEnc (next tr)) ψ)))) = _
    simp only [pow_zero, inv_one, one_mul, zero_coin_sum, hNext]
    trans (∑ a : Outcome P.steps[i]?, f (message i) (reply P.steps[i]? a) (response P.steps[i]? (message i) ψ a))
    · generalize h : P.steps[i]? = s
      cases s with
      | none => change f (message i) [] ψ = ∑ _ : Unit, f (message i) [] ψ; simp
      | some s => rfl
    change _ = ∑ a : Outcome P.steps[i]? × Path P (i + 1) k,
      (if accept (tr ++ ((message i, reply P.steps[i]? a.1) :: pathTranscript P message (i + 1) k a.2)) then
        bornWeight (pathState P message (i + 1) k a.2 (response P.steps[i]? (message i) ψ a.1)) else 0)
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    have hLen' : (tr ++ [(message i, reply P.steps[i]? a)]).length = i + 1 := by
      simp [hLen]
    have hs := ih (i + 1) (tr ++ [(message i, reply P.steps[i]? a)]) hLen'
      (by omega) (response P.steps[i]? (message i) ψ a)
    simpa only [List.append_assoc, List.singleton_append] using hs

end QSampVerif.NativeFixedTranscript
