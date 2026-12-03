import Theorems.Lem_QSampVerif_NativeAdaptiveTapeSchedule

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- Physical report addresses for the literal ordered prover rounds.
An omitted round has the empty reply and consumes no tape addresses. -/
structure AdaptiveRawTape (P : Prover) (tape : ℕ) where
  dst : ∀ (i : ℕ) (s : RoundStep P.n), P.steps[i]? = some s → Fin s.outW.length ↪ Fin tape
  apart : ∀ (i j : ℕ) (s t : RoundStep P.n) (hs : P.steps[i]? = some s) (ht : P.steps[j]? = some t),
    i ≠ j → ∀ p q, dst i s hs p ≠ dst j t ht q

namespace AdaptiveRawTape

variable {P : Prover} {tape : ℕ} (D : AdaptiveRawTape P tape)

/-- The original raw word, with one output slot for every report entry
in the submitted step. Repeated output wires retain their separate slots. -/
def raw (i : ℕ) (a : Qubits tape) : Str :=
  match hs : P.steps[i]? with
  | none => []
  | some s => List.ofFn (a ∘ D.dst i s hs)

/-- Read the same adaptive verifier messages from the recorded replies.
The initial transcript can read a protected earlier history or challenge packet. -/
def replay (next : Transcript → Str) (initial : Qubits tape → Transcript) : ℕ → Qubits tape → Transcript
  | 0,a => initial a
  | i+1,a => let h := replay next initial i a; h++[(next h,D.raw i a)]

theorem raw_eq (i : ℕ) (s : RoundStep P.n) (hs : P.steps[i]? = some s) (a : Qubits tape) :
    D.raw i a = List.ofFn (a ∘ D.dst i s hs) := by
  unfold raw
  split
  · rename_i h
    rw [hs] at h
    contradiction
  · rename_i t ht
    have he : t = s := Option.some.inj (ht.symm.trans hs)
    subst t
    rfl

theorem raw_none (i : ℕ) (hi : P.steps[i]? = none) (a : Qubits tape) : D.raw i a = [] := by
  unfold raw
  split
  · rfl
  · rename_i s hs
    rw [hi] at hs
    contradiction

/-- Replaying the first i rounds only reads their original raw slots. -/
theorem replay_eq (next : Transcript → Str) (initial : Qubits tape → Transcript)
    (i : ℕ) {a b : Qubits tape} (hInitial : initial a = initial b)
    (h : ∀ j < i, D.raw j a = D.raw j b) :
    D.replay next initial i a = D.replay next initial i b := by
  induction i with
  | zero => exact hInitial
  | succ i ih =>
    simp only [replay, ih (fun j hj => h j (by omega)),h i (by omega)]

/-- A final callback may update its whole private work box while the
original raw replay stays unchanged. -/
theorem replay_replaceBits (next : Transcript → Str) (initial : Qubits tape → Transcript)
    (i : ℕ) {work : ℕ} (box : Fin work ↪ Fin tape) (a : Qubits tape) (z : Qubits work)
    (hInitial : initial (Steane.replaceBits box a z) = initial a)
    (hOff : ∀ j < i, ∀ (s : RoundStep P.n) (hs : P.steps[j]? = some s) p, D.dst j s hs p ∉ Set.range box) :
    D.replay next initial i (Steane.replaceBits box a z) = D.replay next initial i a := by
  apply D.replay_eq next initial i hInitial
  intro j hj
  cases hs : P.steps[j]? with
  | none => rw [D.raw_none _ hs,D.raw_none _ hs]
  | some s =>
    rw [D.raw_eq _ _ hs,D.raw_eq _ _ hs]
    exact congrArg List.ofFn (funext fun p => Steane.replaceBits_outside _ _ _ _ (hOff j hj s hs p))

/-- Each newly recorded raw word extends the exact replay of the previous
rounds, provided the compiled callback leaves earlier report addresses alone. -/
theorem replay_record (next : Transcript → Str) (initial : Qubits tape → Transcript)
    (i : ℕ) (s : RoundStep P.n) (hi : P.steps[i]? = some s)
    (a b : Qubits tape) (r : Qubits s.outW.length)
    (hInitial : initial (Steane.replaceBits (D.dst i s hi) b r) = initial a)
    (hPreserve : ∀ j < i, ∀ (t : RoundStep P.n) (hj : P.steps[j]? = some t) (p : Fin t.outW.length), b (D.dst j t hj p) = a (D.dst j t hj p)) :
    D.replay next initial (i+1) (Steane.replaceBits (D.dst i s hi) b r) =
      D.replay next initial i a++[(next (D.replay next initial i a),List.ofFn r)] := by
  let new := Steane.replaceBits (D.dst i s hi) b r
  have hReplay : D.replay next initial i new = D.replay next initial i a := by
    apply D.replay_eq next initial i hInitial
    intro j hj
    cases ht : P.steps[j]? with
    | none => rw [D.raw_none _ ht,D.raw_none _ ht]
    | some t =>
      rw [D.raw_eq _ _ ht,D.raw_eq _ _ ht]
      apply congrArg List.ofFn
      funext p
      exact (Steane.replaceBits_outside _ _ _ _
        (fun ⟨q,hq⟩ => D.apart i j s t hi ht (by omega) q p hq)).trans
        (hPreserve j hj t ht p)
  have hRaw : D.raw i new = List.ofFn r := by
    rw [D.raw_eq i s hi]
    exact congrArg List.ofFn (funext (Steane.replaceBits_inside _ _ _))
  change (D.replay next initial i new)++[(next (D.replay next initial i new),D.raw i new)] = _
  rw [hReplay,hRaw]

end AdaptiveRawTape

end QSampVerif.NativeFixedTranscript
