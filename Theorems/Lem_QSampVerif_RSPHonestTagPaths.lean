import Theorems.Lem_QSampVerif_RSPHonestCounterLaw
import Theorems.Lem_QSampVerif_RSPHonestScheduleSupport
import Theorems.Lem_QSampVerif_RSPTagRoundEffect

set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity

private theorem zero_coin_sum (w : ℝ) : (∑ _ : Qubits 0, w) = w := by simp

/-- Expand only the tape-determined prefix, retaining the adaptive continuation
at each literal projected transcript and state. -/
theorem runFrom_prefix_paths (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool)
    (message : ℕ → Str) (cutoff : ℕ)
    (hFixed : ∀ tr : Transcript, tr.length < cutoff → next tr = message tr.length)
    (i k remaining : ℕ) (tr : Transcript) (hLen : tr.length = i) (hCut : i + k ≤ cutoff)
    (ψ : QState P.n) :
    runFrom (party next accept) P (some [true]) i (k + remaining) tr ψ =
      ∑ a : Path P i k, runFrom (party next accept) P (some [true]) (i + k) remaining
        (tr ++ pathTranscript P message i k a) (pathState P message i k a ψ) := by
  induction k generalizing i tr ψ with
  | zero =>
    change _ = ∑ _ : Unit, runFrom (party next accept) P (some [true]) (i + 0) remaining (tr ++ []) ψ
    simp
  | succ k ih =>
    have hNext : next tr = message i := (hFixed tr (by omega)).trans (congrArg message hLen)
    rw [show k + 1 + remaining = (k + remaining) + 1 by omega]
    let f (msg raw : Str) (φ : QState P.n) :=
      runFrom (party next accept) P (some [true]) (i + 1) (k + remaining) (tr ++ [(msg, raw)]) φ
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
      runFrom (party next accept) P (some [true]) (i + (k + 1)) remaining
        (tr ++ ((message i, reply P.steps[i]? a.1) :: pathTranscript P message (i + 1) k a.2))
        (pathState P message (i + 1) k a.2 (response P.steps[i]? (message i) ψ a.1))
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    have hLen' : (tr ++ [(message i, reply P.steps[i]? a)]).length = i + 1 := by simp [hLen]
    have hs := ih (i + 1) (tr ++ [(message i, reply P.steps[i]? a)]) hLen'
      (by omega) (response P.steps[i]? (message i) ψ a)
    simpa only [f, List.append_assoc, List.singleton_append, show i + 1 + k = i + (k + 1) by omega] using hs

/-- Summing all projected paths preserves the mass of the incoming state. -/
theorem pathState_sum_mass (P : Prover) (message : ℕ → Str) (i k : ℕ) (ψ : QState P.n) :
    (∑ a : Path P i k, bornWeight (pathState P message i k a ψ)) = bornWeight ψ := by
  induction k generalizing i ψ with
  | zero => change (∑ _ : Unit, bornWeight ψ) = _; simp
  | succ k ih =>
    change (∑ a : Outcome P.steps[i]? × Path P (i + 1) k,
      bornWeight (pathState P message (i + 1) k a.2 (response P.steps[i]? (message i) ψ a.1))) = _
    rw [Fintype.sum_prod_type]
    simp only [ih]
    have hRound (s : Option (RoundStep P.n)) :
        (∑ a : Outcome s, bornWeight (response s (message i) ψ a)) = bornWeight ψ := by
      cases s with
      | none =>
        change (∑ _ : Unit, bornWeight ψ) = _
        simp
      | some s =>
        change (∑ a : Qubits s.outW.length,
          bornWeight (project s.outW a (runLayered s.circ (loadX s.inW (padEnc (message i)) ψ)))) =
          bornWeight ψ
        rw [bornWeight_sum_project]
        exact (runLayered_preserves_born_weight _ _).trans (bornWeight_loadX _ _ _)
    exact hRound P.steps[i]?

end QSampVerif.NativeFixedTranscript

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript IndependentEnsembleHybrid
open BoundedStackExecution Turing
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
variable {r : ℕ} [NeZero r] (d : HonestRSPSchedule r)

/-- Fixed-tape instance of the literal source verifier including its final
adaptive tag round. -/
def rspTagTapeParty (S : QFHEScheme) (κ L bits C₀ depth r : ℕ) [NeZero r]
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) : ClassicalParty :=
  NativeFixedTranscript.party
    (fun tr => rspVerifierNext S κ L bits C₀ depth r modes decode tape (tr.map Prod.snd))
    (fun tr => rspVerifierAccepted S κ L bits C₀ depth r modes decode tape (tr.map Prod.snd))

private theorem rspTag_accept_prefix (S : QFHEScheme) (κ L bits C₀ depth : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) (raw : List Str) (tag : Str)
    (hRaw : raw.length = 2 * rspAttemptCount C₀ modes.length depth) :
    let log := rspVerifierPrefixLog S κ L bits C₀ depth modes decode tape raw
    rspVerifierAccepted S κ L bits C₀ depth r modes decode tape (raw ++ [tag]) =
      (rspAttemptChecks C₀ depth modes.length log && rspTagReplyAccepted r log tag) := by
  unfold rspVerifierAccepted
  have hTake : (raw ++ [tag]).take (2 * rspAttemptCount C₀ modes.length depth) = raw := by
    rw [← hRaw]
    simp
  have hGet : (raw ++ [tag]).getD (2 * rspAttemptCount C₀ modes.length depth) [] = tag := by
    rw [← hRaw, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
    simp
  dsimp only
  rw [hTake, hGet]
  simp [List.length_append, hRaw]

omit [NeZero r] in
private theorem honestTag_lookup :
    (d.prover A).steps[2 * d.attempts]? = some (d.tag.step A) := by
  change (d.sourceSteps A ++ [d.tag.step A])[2 * d.attempts]? = _
  have hLength := d.sourceSteps_length A
  rw [List.getElem?_append_right (by omega)]
  simp [hLength]

/-- For each fixed tape, the actual honest protocol is a sum over the
physical source paths that pass the counters followed by their actual tag effects. -/
theorem HonestRSPSchedule.fixedTape_tag_acceptance (S : QFHEScheme) (κ L bits C₀ depth : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str)
    (hAttempts : d.attempts = rspAttemptCount C₀ modes.length depth) :
    let message := rspIndexedMessage S κ L bits C₀ depth modes tape
    let party := rspTagTapeParty S κ L bits C₀ depth r modes decode tape
    runParty party (d.prover A) (2 * d.attempts + 1) (some [true]) =
      ∑ a : Path (d.prover A) 0 (2 * d.attempts),
        let raw := (pathTranscript (d.prover A) message 0 (2 * d.attempts) a).map Prod.snd
        let log := rspVerifierPrefixLog S κ L bits C₀ depth modes decode tape raw
        if rspAttemptChecks C₀ depth modes.length log then
          (quad (nativeRoundEffect (d.tag.step A) (rspVerifierTagMessage r log) (rspTagReplyAccepted r log))
            (pathState (d.prover A) message 0 (2 * d.attempts) a (zeroState (d.prover A).n))).re else 0 := by
  let P := d.prover A
  let N := d.attempts
  let message := rspIndexedMessage S κ L bits C₀ depth modes tape
  let next (tr : Transcript) := rspVerifierNext S κ L bits C₀ depth r modes decode tape (tr.map Prod.snd)
  let accept (tr : Transcript) := rspVerifierAccepted S κ L bits C₀ depth r modes decode tape (tr.map Prod.snd)
  let C := NativeFixedTranscript.party next accept
  have hFixed (tr : Transcript) (h : tr.length < 2 * N) : next tr = message tr.length := by
    have hRaw : (tr.map Prod.snd).length < 2 * rspAttemptCount C₀ modes.length depth := by
      simpa only [List.length_map, ← hAttempts] using h
    simpa only [next, message, List.length_map] using
      rspVerifierNext_eq_indexedMessage S κ L bits C₀ depth r modes decode tape (tr.map Prod.snd) hRaw
  change runFrom C P (some [true]) 0 (2 * N + 1) [] (zeroState P.n) = _
  rw [show runFrom C P (some [true]) 0 (2 * N + 1) [] (zeroState P.n) = _ from
    runFrom_prefix_paths P next accept message (2 * N) hFixed 0 (2 * N) 1 [] rfl (by simp) (zeroState P.n)]
  apply Finset.sum_congr rfl
  intro a _
  let tr := pathTranscript P message 0 (2 * N) a
  let raw := tr.map Prod.snd
  let log := rspVerifierPrefixLog S κ L bits C₀ depth modes decode tape raw
  let ψ : QState (d.tag.width A) := pathState P message 0 (2 * N) a (zeroState P.n)
  let tag := d.tag.step A
  have hRaw : raw.length = 2 * rspAttemptCount C₀ modes.length depth := by
    simp only [raw, List.length_map, tr, pathTranscript_length, N, hAttempts]
  have hAccept (msg final : Str) : accept (tr ++ [(msg, final)]) =
      (rspAttemptChecks C₀ depth modes.length log && rspTagReplyAccepted r log final) := by
    unfold accept
    rw [List.map_append, List.map_cons, List.map_nil]
    exact rspTag_accept_prefix S κ L bits C₀ depth modes decode tape raw final hRaw
  have hNext : next tr =
      if rspAttemptChecks C₀ depth modes.length log then rspVerifierTagMessage r log else [] :=
    rspVerifierNext_tag S κ L bits C₀ depth r modes decode tape raw hRaw
  simp only [Nat.zero_add, List.nil_append]
  change runFrom C P (some [true]) (2 * N) 1 tr ψ =
    if rspAttemptChecks C₀ depth modes.length log then
      (quad (nativeRoundEffect tag (rspVerifierTagMessage r log) (rspTagReplyAccepted r log)) ψ).re else 0
  simp only [runFrom, C, NativeFixedTranscript.party, pow_zero, inv_one, one_mul,
    show P.steps[2 * N]? = some tag from honestTag_lookup A d, hAccept, hNext]
  let m := if rspAttemptChecks C₀ depth modes.length log then rspVerifierTagMessage r log else []
  let outcomeMass (q : Qubits tag.outW.length) :=
    bornWeight (project tag.outW q (runLayered tag.circ (loadX tag.inW (padEnc m) ψ)))
  change (∑ _ : Qubits 0, ∑ q : Qubits tag.outW.length, outcomeMass q *
    (if (some [rspAttemptChecks C₀ depth modes.length log && rspTagReplyAccepted r log (List.ofFn q)] : Option Str)
      = some [true] then 1 else 0)) = _
  rw [NativeFixedTranscript.zero_coin_sum]
  cases h : rspAttemptChecks C₀ depth modes.length log
  · simp
  · simp only [Bool.true_and, Option.some.injEq, List.cons.injEq, and_true, if_true]
    rw [nativeRoundEffect_evaluate tag (rspVerifierTagMessage r log) (rspTagReplyAccepted r log) ψ]
    apply Finset.sum_congr rfl
    intro q _
    cases rspTagReplyAccepted r log (List.ofFn q) <;> simp [outcomeMass, m, h]

/-- The original prefix event and its Boolean complement exhaust the actual
fixed-tape experiment, including every physical report branch. -/
theorem rspPrefixTapeParty_complement (S : QFHEScheme) (κ L bits C₀ depth r : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str)
    (P : Prover) (rounds : ℕ) (hRounds : rounds ≤ 2 * rspAttemptCount C₀ modes.length depth)
    (event : RSPAttemptLog → Bool) :
    runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes decode tape event) P rounds (some [true]) +
      runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes decode tape (fun log => !(event log))) P rounds
        (some [true]) = 1 := by
  rw [rspPrefixTapeParty_eq_paths S κ L bits C₀ depth r modes decode tape event P rounds hRounds,
    rspPrefixTapeParty_eq_paths S κ L bits C₀ depth r modes decode tape _ P rounds hRounds]
  rw [← Finset.sum_add_distrib]
  trans ∑ a : Path P 0 rounds, bornWeight (pathState P (rspIndexedMessage S κ L bits C₀ depth modes tape)
    0 rounds a (zeroState P.n))
  · apply Finset.sum_congr rfl
    intro a _
    cases event (rspVerifierPrefixLog S κ L bits C₀ depth modes decode tape
      ((pathTranscript P (rspIndexedMessage S κ L bits C₀ depth modes tape) 0 rounds a).map Prod.snd)) <;> simp
  · exact (pathState_sum_mass P _ 0 rounds _).trans (bornWeight_zeroState _)

end QSampVerif.HNTest.NativeMeasurement
