import Theorems.Lem_QSampVerif_RSPNativeMarkedCounterRun
import Theorems.Lem_QSampVerif_HNNativeRecordedSourceMoment

set_option autoImplicit false
set_option maxRecDepth 3400
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators

variable {S : QFHEScheme} {κ L bits : ℕ}

theorem rspMarkedCounterWord_of_counts_length_le {i K d : ℕ} (c : SourceCounters i K d) :
    (rspMarkedCounterWord (min K c.keeps.val) c.tests.val c.wins.val c.marks.val c.failures.val c.aborted).length ≤
      12*i + 2*(K+d) + 12 := by
  rw [rspMarkedCounterWord_length]
  have hk := (Nat.min_le_right K c.keeps.val).trans (Nat.le_of_lt_succ c.keeps.isLt)
  have ht := Nat.le_of_lt_succ c.tests.isLt
  have hw := Nat.le_of_lt_succ c.wins.isLt
  have hm := Nat.le_of_lt_succ c.marks.isLt
  have hf := Nat.le_of_lt_succ c.failures.isLt
  omega

/-- Before terminal shortage completion, every slot on the original
attempt clock is either a keep or a test. -/
theorem rspIndexedMarkedCounters_clock (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (tape : RSPMarkedTape modes.length)
    (bad expectedBad : ℕ → Bool) (i : ℕ) :
    let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i
    C.tests.val + C.keeps.val = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i
    let report := rspIndexedMarkedCounterReport decode C₀ d modes coins reply tape bad expectedBad i C.keeps.val
    change (report.advance C).tests.val + (report.advance C).keeps.val = i+1
    change C.tests.val + C.keeps.val = i at ih
    cases report with
    | test _ =>
      change C.tests.val + 1 + C.keeps.val = i+1
      omega
    | keep _ _ _ _ =>
      change C.tests.val + (C.keeps.val + 1) = i+1
      omega

private theorem sourceCounter_eq {i K d : ℕ} (a b : SourceCounters i K d)
    (hTests : a.tests.val = b.tests.val) (hWins : a.wins.val = b.wins.val)
    (hKeeps : a.keeps.val = b.keeps.val) (hMarks : a.marks.val = b.marks.val)
    (hFailed : a.failures.val = b.failures.val) (hAbort : a.aborted = b.aborted) : a = b := by
  have hT : a.tests = b.tests := Fin.ext hTests
  have hW : a.wins = b.wins := Fin.ext hWins
  have hK : a.keeps = b.keeps := Fin.ext hKeeps
  have hM : a.marks = b.marks := Fin.ext hMarks
  have hF : a.failures = b.failures := Fin.ext hFailed
  cases a
  cases b
  simp_all

/-- The exact six-field counter program can condition the full weighted
experiment even after its retained list saturates. At a fixed clock value,
the test count determines the total number of keeps. -/
theorem rspIndexedMarkedCounterEvent_word_iff (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (tape : RSPMarkedTape modes.length)
    (bad expectedBad : ℕ → Bool) (i : ℕ) (target : SourceCounters i modes.length d)
    (hClock : target.tests.val + target.keeps.val = i) :
    let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i
    let log := rspIndexedLog decode C₀ d modes coins reply i
    rspMarkedCounterWord log.retained.length log.tests log.wins C.marks.val C.failures.val C.aborted =
      rspMarkedCounterWord (min modes.length target.keeps.val) target.tests.val target.wins.val target.marks.val
        target.failures.val target.aborted ↔ C = target := by
  dsimp only
  have hCurrent := rspIndexedMarkedCounters_clock decode C₀ d modes coins reply tape bad expectedBad i
  obtain ⟨_, hTest, hWin, hKeep⟩ := rspIndexedMarkedCounters_log decode C₀ d modes coins reply tape bad expectedBad i
  rw [← hTest, ← hWin, hKeep, rspMarkedCounterWord_eq_iff]
  constructor
  · rintro ⟨_, ht, hw, hm, hf, ha⟩
    have hk : (rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i).keeps.val = target.keeps.val := by
      dsimp only at hCurrent
      omega
    exact sourceCounter_eq _ _ ht hw hk hm hf ha
  · rintro rfl
    simp

namespace NativeLabel.MarkedRuntimeAttempt

open NativeMarkedKeepLayout

/-- Use the original bounded-stage circuit truncated at the conditioning
clock, with exactly the same packet prepass as the full marked run. -/
def prefixCircuit {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra)
    (prepass : Layered (arenaWidth n N extra)) (i : ℕ) : Layered (arenaWidth n N extra) :=
  singletonLayers (prepass ++ ((List.finRange N).take i).flatMap fun j => (A j).circuit j)

theorem prefixCircuit_run_from {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra)
    (prepass : Layered (arenaWidth n N extra)) (i : ℕ) (input : QState (arenaWidth n N extra)) :
    runLayered (prefixCircuit A prepass i) input =
      ((List.finRange N).take i).foldl (fun ψ j => runLayered ((A j).circuit j) ψ) (runLayered prepass input) := by
  rw [prefixCircuit, singletonLayers_run, show ∀ (a b : Layered (arenaWidth n N extra)) ψ,
    runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) from fun _ _ _ => List.foldl_append ..]
  generalize runLayered prepass input = ψ
  induction ((List.finRange N).take i) generalizing ψ with
  | nil => rfl
  | cons j tail ih =>
    simp only [List.flatMap_cons, List.foldl_cons, runLayered, List.foldl_append]
    exact ih _

theorem prefixCircuit_run {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra)
    (prepass : Layered (arenaWidth n N extra)) (i : ℕ) :
    runLayered (prefixCircuit A prepass i) (zeroState (arenaWidth n N extra)) = prefixState A prepass i :=
  prefixCircuit_run_from A prepass i _

/-- The literal first and second raw reply address lists supplied to the
classical counter program, in the physical schedule's chronological order. -/
def rawReplyRows {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra) (i : ℕ) :
    List (List (Fin (arenaWidth n N extra))) :=
  ((List.finRange N).take i).flatMap fun j =>
    [List.ofFn fun k => arenaTail n N extra ((A j).firstPorts.report k),
      List.ofFn fun k => arenaTail n N extra ((A j).secondPorts.report k)]

theorem rawReplyRows_length {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra) (i : ℕ) (hi : i ≤ N) :
    (rawReplyRows A i).length = 2 * i := by
  have hLen (idx : List (Fin N)) : (idx.flatMap fun j =>
      [List.ofFn fun k => arenaTail n N extra ((A j).firstPorts.report k),
        List.ofFn fun k => arenaTail n N extra ((A j).secondPorts.report k)]).length = 2 * idx.length := by
    induction idx with
    | nil => rfl
    | cons j tail ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega
  rw [rawReplyRows, hLen, List.length_take, List.length_finRange, min_eq_left hi]

private theorem completeRawRows {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra)
    (clip : ℕ) (x : Qubits (arenaWidth n N extra)) (idx : List (Fin N)) :
    rspCompletedReplies ((idx.flatMap fun j =>
      [List.ofFn fun k => arenaTail n N extra ((A j).firstPorts.report k),
        List.ofFn fun k => arenaTail n N extra ((A j).secondPorts.report k)]).map fun row => (row.map x).take clip) =
      idx.map (fun j => rawReply A clip x j.val) := by
  induction idx with
  | nil => rfl
  | cons j tail ih =>
    simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append,
      List.map_ofFn, rspCompletedReplies, rawReply, dif_pos j.isLt]
    congr 1

/-- The literal raw addresses and the original clipped verifier parser
produce precisely the per-attempt rows of the protected counter readout. -/
theorem rawReplyRows_log {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra) (i : ℕ) (hi : i ≤ N)
    (decode : RSPFirstDecoder) (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode) (seed : Str)
    (x : Qubits (arenaWidth n N extra)) :
    let coins := fun j => rspAttemptCoinsAt S κ L bits j seed
    rspVerifierPrefixLog S κ L bits C₀ d modes decode seed ((rawReplyRows A i).map fun row => (row.map x).take clip) =
      rspIndexedLog decode C₀ d modes coins (rawReply A clip x) i := by
  dsimp only
  rw [rspVerifierPrefixLog_eq_indexed, List.length_map, rawReplyRows_length A i hi, Nat.mul_div_cancel_left _ (by decide),
    rspIndexedLog_eq_replay, rspIndexedLog_eq_replay]
  congr 1
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  have h : rspCompletedReplies ((rawReplyRows A i).map fun row => (row.map x).take clip) =
      ((List.finRange N).take i).map (fun j => rawReply A clip x j.val) := completeRawRows A clip x _
  rw [h, List.getD_eq_getElem _ _ (by simpa [List.length_take, min_eq_left hi] using hj'), List.getElem_map,
    List.getElem_take, List.getElem_finRange]
  rfl

end NativeLabel.MarkedRuntimeAttempt

/-- The chronological failure count is exactly the tally of all occupied
per-attempt failure records, including the outcome that may cause abort. -/
theorem rspIndexedMarkedCounterFailure_tally (decode : RSPFirstDecoder) (C₀ d : ℕ)
    (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str)
    (tape : RSPMarkedTape modes.length) (bad expectedBad failure : ℕ → Bool) (i : ℕ)
    (hFailure : ∀ j < i,
      let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad j
      let report := rspIndexedMarkedCounterReport decode C₀ d modes coins reply tape bad expectedBad j C.keeps.val
      failure j = report.countedFailure C) :
    ((List.range i).map failure).count true =
      (rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i).failures.val := by
  induction i with
  | zero => rfl
  | succ i ih =>
    let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i
    let report := rspIndexedMarkedCounterReport decode C₀ d modes coins reply tape bad expectedBad i C.keeps.val
    have hOld : ((List.range i).map failure).count true = C.failures.val :=
      ih (fun j hj => hFailure j (hj.trans (Nat.lt_succ_self i)))
    have hNext : (report.advance C).failures.val = C.failures.val + (failure i).toNat :=
      (report.advance_failures C (rspIndexedMarkedCounters_tape decode C₀ d modes coins reply tape bad expectedBad i).2).trans
        (congrArg (fun b => C.failures.val + b.toNat) (hFailure i (Nat.lt_succ_self i)).symm)
    change _ = (report.advance C).failures.val
    rw [List.range_succ, List.map_append, List.count_append, hOld, hNext]
    cases hf : failure i <;> simp [hf]

open NativeLabel NativeMarkedKeepLayout in
/-- The complete measured failure bank for one original prefix, read in
attempt order. These wires are outside the shared prover core. -/
def markedFailureWires (n N extra i : ℕ) : List (Fin (arenaWidth n N extra)) :=
  ((List.finRange N).take i).map fun j => attemptPlacement n N extra j (outcome n .failure)

open NativeLabel NativeMarkedKeepLayout NativeLabel.MarkedRuntimeAttempt in
/-- The installed per-attempt failure bits give the exact input word of the
common-event machine. Local native round correctness supplies the single
record identity, which is needed only for the occupied trajectory. -/
theorem nativeMarkedFailureWires_tally {S : QFHEScheme} {n N extra seedWidth : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (i : ℕ) (hi : i ≤ N) (decode : RSPFirstDecoder)
    (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
    (x : Qubits (arenaWidth n N extra)) (tape : RSPMarkedTape modes.length)
    (hEach : ∀ j < i,
      let coins := fun t => rspAttemptCoinsAt S κ L bits t (List.ofFn (x ∘ arenaTail n N extra ∘ seed))
      let C := nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed (fun _ => tape) j x
      let report := rspIndexedMarkedCounterReport decode C₀ d modes coins (rawReply A clip x) tape
        (fun t => !goodHistoryRead x t) (outcomeRead x .expectedBad) j C.keeps.val
      outcomeRead x .failure j = report.countedFailure C) :
    ((markedFailureWires n N extra i).map x).count true =
      (nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed (fun _ => tape) i x).failures.val := by
  have hList : (markedFailureWires n N extra i).map x = (List.range i).map (outcomeRead x .failure) := by
    apply List.ext_getElem
    · simp [markedFailureWires, hi]
    · intro j hj₀ hj₁
      have hJ : j < N := (by simpa using hj₁ : j < i).trans_le hi
      simp only [markedFailureWires, List.getElem_map, List.getElem_take, List.getElem_finRange, List.getElem_range,
        outcomeRead, dif_pos hJ]
      rfl
  rw [hList]
  exact rspIndexedMarkedCounterFailure_tally decode C₀ d modes _ _ tape _ _ _ i hEach


section

open NativeLabel NativeMarkedKeepLayout NativeTapeTemplate HonestSourceEval UnaryTupleArithmetic

/-- After computing the original retained count, the counter machine needs
only the corresponding prefix of the presampled mark tape. This counts
marks after the last substitution without adding a gate to every round. -/
theorem rspMarkedCounterOfTape_polytime {f : Str → Str} (hf : PolyTimeComputable f) :
    ∃ g : Str → Str, PolyTimeComputable g ∧ ∀ (original marks failures : Str) (aborted : Bool) (kept tested won : ℕ),
      f original = rspCounterWord kept tested won →
      g (tup [original, marks, failures, [aborted]]) =
        rspMarkedCounterWord kept tested won ((marks.take kept).count true) (failures.count true) aborted := by
  obtain ⟨collect, hCollect, hValue⟩ := rspMarkedCounter_polytime hf
  obtain ⟨take, hTake, hTakeEq⟩ := takePrefix_polytime
  obtain ⟨getKept, hKept, hKeptEq⟩ := tupField_polytime (0 : Fin 3)
  choose field hField hDecode using (fun j : Fin 4 => tupField_polytime j)
  let tally := getKept ∘ f ∘ field 0
  let included (w : Str) := take (tup [tally w, field 1 w])
  have hTally := hKept.comp (hf.comp (hField 0))
  have hIncluded : PolyTimeComputable included := hTake.comp (hTally.tup2 (hField 1))
  let args : List (Str → Str) := [field 0, included, field 2, field 3]
  have hArgs : PolyTimeComputable (fun w => tup (args.map (fun g => g w))) := by
    apply tuple_polytime
    intro g hg
    simp only [args, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hIncluded
    · exact hField 2
    · exact hField 3
  refine ⟨_, hCollect.comp hArgs, ?_⟩
  intro original marks failures aborted kept tested won hValue₀
  let fields : Fin 4 → Str := ![original, marks, failures, [aborted]]
  let w := tup (List.ofFn fields)
  have hRead (j : Fin 4) : field j w = fields j := hDecode j fields
  have hCount : tally w = unary kept := by
    change getKept (f (field 0 w)) = _
    rw [hRead, show fields 0 = original by rfl, hValue₀]
    exact hKeptEq ![unary kept, unary tested, unary won]
  have hTakeOut : included w = marks.take kept := by
    change take (tup [tally w, field 1 w]) = _
    rw [hCount, hRead, show fields 1 = marks by rfl, hTakeEq]
  change collect (tup (args.map (fun g => g w))) = _
  simp only [args, List.map_cons, List.map_nil, hRead, hTakeOut]
  change collect (tup [original, marks.take kept, failures, [aborted]]) = _
  rw [hValue original (marks.take kept) failures aborted, hValue₀]
  rfl

/-- Read the real raw answers with the verifier's cap and compute the
counter word inside the marked prefix, directly from the placed tape and
record addresses. Only the measured failure and carried abort readings
require an occupied-fiber correctness certificate. -/
theorem nativeMarkedCounterOfTape_program {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {n N extra seedWidth : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra) (i : ℕ) (_hi : i ≤ N)
        (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
        (mark : Fin modes.length → Fin extra) (failures : List (Fin (arenaWidth n N extra)))
        (aborted : Fin (arenaWidth n N extra)) (code input : Str) (V : ClassicalVerifier) (_hClip : V.msgBound input = clip)
        (x : Qubits (arenaWidth n N extra)) (tape : RSPMarkedTape modes.length),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        (∀ j, x (arenaTail n N extra (mark j)) = tape.marks j) →
        let C := nativeMarkedRunCounters (S := S) A (sourceFirstDecoder code) C₀ d κ L bits clip modes seed (fun _ => tape) i x
        let source := seed.trans (arenaTail n N extra)
        let original := rspCounterTemplate source (MarkedRuntimeAttempt.rawReplyRows A i) clip C₀ d κ L bits i modes code input
        let markTape := List.ofFn fun j => arenaTail n N extra (mark j)
        let randomness := List.ofFn (x ∘ arenaTail n N extra ∘ seed)
        let coins := fun j => rspAttemptCoinsAt S κ L bits j randomness
        let log := rspIndexedLog (sourceFirstDecoder code) C₀ d modes coins (MarkedRuntimeAttempt.rawReply A clip x) i
        ((failures.map x).count true = C.failures.val) → x aborted = C.aborted →
        f (instantiate x (rspMarkedCounterTemplate original markTape failures aborted)) =
          rspMarkedCounterWord log.retained.length log.tests log.wins C.marks.val C.failures.val C.aborted := by
  obtain ⟨base, hBase, hBaseOut⟩ := rspCounterTemplate_polytime hS
  obtain ⟨f, hf, hOut⟩ := rspMarkedCounterOfTape_polytime hBase
  refine ⟨f, hf, ?_⟩
  intro n N extra seedWidth A i hi C₀ d κ L bits clip modes seed mark failures aborted code input V hClip x tape hC hd hdK hMark
  dsimp only
  intro hFailed hAbort
  let randomness := List.ofFn (x ∘ arenaTail n N extra ∘ seed)
  let coins := fun j => rspAttemptCoinsAt S κ L bits j randomness
  let log := rspIndexedLog (sourceFirstDecoder code) C₀ d modes coins (MarkedRuntimeAttempt.rawReply A clip x) i
  let C := nativeMarkedRunCounters (S := S) A (sourceFirstDecoder code) C₀ d κ L bits clip modes seed (fun _ => tape) i x
  let rows := MarkedRuntimeAttempt.rawReplyRows A i
  let original := rspCounterTemplate (seed.trans (arenaTail n N extra)) rows clip C₀ d κ L bits i modes code input
  let markTape := List.ofFn fun j => arenaTail n N extra (mark j)
  change f (instantiate x (rspMarkedCounterTemplate original markTape failures aborted)) =
    rspMarkedCounterWord log.retained.length log.tests log.wins C.marks.val C.failures.val C.aborted
  have hReplay : rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) randomness
      (rows.map fun row => (row.map x).take clip) = log :=
    MarkedRuntimeAttempt.rawReplyRows_log A i hi (sourceFirstDecoder code) C₀ d κ L bits clip modes randomness x
  have hUnmarked : base (instantiate x original) = rspCounterWord log.retained.length log.tests log.wins := by
    have ho := hBaseOut (seed.trans (arenaTail n N extra)) rows clip C₀ d κ L bits i modes code input x V hClip
      (MarkedRuntimeAttempt.rawReplyRows_length A i hi).symm hC hd hdK
    let prior := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) randomness
      (rows.map fun row => (row.map x).take clip)
    change base (instantiate x original) = rspCounterWord prior.retained.length prior.tests prior.wins at ho
    rw [show prior = log from hReplay] at ho
    exact ho
  have hTape : markTape.map x = tape.markWord := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext hMark)
  have hCount : (tape.markWord.take log.retained.length).count true = C.marks.val := by
    obtain ⟨_, _, _, hK⟩ := rspIndexedMarkedCounters_log (sourceFirstDecoder code) C₀ d modes coins
      (MarkedRuntimeAttempt.rawReply A clip x) tape (fun j => !MarkedRuntimeAttempt.goodHistoryRead x j)
      (MarkedRuntimeAttempt.outcomeRead x .expectedBad) i
    have hM := (rspIndexedMarkedCounters_tape (sourceFirstDecoder code) C₀ d modes coins
      (MarkedRuntimeAttempt.rawReply A clip x) tape (fun j => !MarkedRuntimeAttempt.goodHistoryRead x j)
      (MarkedRuntimeAttempt.outcomeRead x .expectedBad) i).1
    change log.retained.length = min modes.length C.keeps.val at hK
    change C.marks.val = SourceCounters.tapeCount tape.marks C.keeps.val at hM
    rw [hK, tape.markWord_count, hM]
    unfold SourceCounters.tapeCount
    apply Finset.sum_congr rfl
    intro j _
    have hLt : j.val < min modes.length C.keeps.val ↔ j.val < C.keeps.val := lt_min_iff.trans (and_iff_right j.isLt)
    rw [if_congr hLt rfl rfl]
  rw [rspMarkedCounterTemplate_instantiate, hOut _ _ _ _ _ _ _ hUnmarked, hTape, hCount]
  change (failures.map x).count true = C.failures.val at hFailed
  change x aborted = C.aborted at hAbort
  rw [hFailed, hAbort]

end

section

open NativeLabel NativeMarkedKeepLayout NativeTapeTemplate NativeIndependentPrefixes Turing BoundedStackExecution E261Clock
open scoped BigOperators Classical Matrix
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- Common events have the actual original attempt clock. Invalid counter
words can never occur on the compiled prefix. -/
theorem nativeMarkedRun_commonEvent_clock {S : QFHEScheme} {n N extra seedWidth : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (prepass : Layered (arenaWidth n N extra)) (i : ℕ)
    (decode : RSPFirstDecoder) (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode)
    (seed : Fin seedWidth ↪ Fin extra) (tape : Qubits (arenaWidth n N extra) → RSPMarkedTape modes.length)
    (c : SourceCounters i modes.length d) (γ : ℝ) (hγ : 0 < γ)
    (hCommon : γ ≤ (nativeMarkedRunTrajectory (S := S) A prepass decode C₀ d κ L bits clip modes seed tape).mass i c) :
    c.tests.val + c.keeps.val = i := by
  by_contra hClock
  apply (hγ.trans_le hCommon).ne'
  unfold NativeMarkedCounterTrajectory.mass
  apply Finset.sum_eq_zero
  intro x _
  apply if_neg
  intro h
  change nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape i x = c at h
  have hc : (nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape i x).tests.val +
      (nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape i x).keeps.val = i :=
    rspIndexedMarkedCounters_clock decode C₀ d modes _ _ (tape x) _ _ i
  exact hClock (h ▸ hc)

/-- Add the exact measured counter condition to the literal native prefix.
The old quantum payload and all protected histories remain available. -/
noncomputable def markedCounterEventCircuit {f : Str → Str} {n N extra m : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (prepass : Layered (arenaWidth n N extra)) (i : ℕ)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (cap t : ℕ)
    (P : ProgramLayout m (arenaWidth n N extra) (Padded.width M.toTM2ComputableAux cap t))
    (F : NativeLiteralMatch.Layout m) (word : Template (arenaWidth n N extra)) : Layered m :=
  singletonLayers (Steane.embedCircuit P.source (MarkedRuntimeAttempt.prefixCircuit A prepass i) ++
    programFlagCircuit M cap t P F word)

/-- Condition on a common counter event in the exact early native program.
The cap may count only allocated keeps because the test count, at the
fixed prefix clock, determines how many keep outcomes occurred. -/
theorem markedCounterEventCircuit_acceptedEffect {f : Str → Str} {n N extra m k seedWidth : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (prepass : Layered (arenaWidth n N extra)) (i : ℕ)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (cap t : ℕ)
    (P : ProgramLayout m (arenaWidth n N extra) (Padded.width M.toTM2ComputableAux cap t))
    (F : NativeLiteralMatch.Layout m) (word : Template (arenaWidth n N extra))
    (decode : RSPFirstDecoder) (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode)
    (seed : Fin seedWidth ↪ Fin extra) (tape : Qubits (arenaWidth n N extra) → RSPMarkedTape modes.length)
    (target : SourceCounters i modes.length d) (hClock : target.tests.val + target.keeps.val = i)
    (payload : Fin k ↪ Fin (arenaWidth n N extra))
    (hPayload : ∀ x v, instantiate (Steane.replaceBits payload x v) word = instantiate x word)
    (hPattern : F.pattern = List.ofFn fun j => (P.work (Padded.outputWire M.toTM2ComputableAux cap t j),
      paddedBank cap (rspMarkedCounterWord (min modes.length target.keeps.val) target.tests.val target.wins.val
        target.marks.val target.failures.val target.aborted) j))
    (hZeroOff : F.zero ∉ Set.range P.work) (hFlagsOff : ∀ j, F.flags j ∉ Set.range P.work)
    (hTargetOff : F.target ∉ Set.range P.work)
    (hZeroSource : F.zero ∉ Set.range P.source) (hFlagsSource : ∀ j, F.flags j ∉ Set.range P.source)
    (hTargetSource : F.target ∉ Set.range P.source)
    (hTime : M.time.eval word.length ≤ t) (hCap : word.length + t * pushMax M.tm.m ≤ cap)
    (hFit : ∀ x, MarkedRuntimeAttempt.prefixState A prepass i x ≠ 0 → (f (instantiate x word)).length ≤ cap)
    (hGoal : (rspMarkedCounterWord (min modes.length target.keeps.val) target.tests.val target.wins.val
      target.marks.val target.failures.val target.aborted).length ≤ cap)
    (hOutput : ∀ x, MarkedRuntimeAttempt.prefixState A prepass i x ≠ 0 →
      let coins := fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (x ∘ arenaTail n N extra ∘ seed))
      let log := rspIndexedLog decode C₀ d modes coins (MarkedRuntimeAttempt.rawReply A clip x) i
      let C := nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape i x
      f (instantiate x word) = rspMarkedCounterWord log.retained.length log.tests log.wins C.marks.val C.failures.val C.aborted)
    (effect : Matrix (Qubits k) (Qubits k) ℂ) :
    let ψ := MarkedRuntimeAttempt.prefixState A prepass i
    let output := runLayered (markedCounterEventCircuit A prepass i M cap t P F word) (zeroState m)
    acceptedEffect (payload.trans P.source) F.target output effect =
      ∑ x : Qubits (arenaWidth n N extra),
        if nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape i x = target then
          star (ψ x) * (embedOp effect payload *ᵥ ψ) x else 0 := by
  let ψ := MarkedRuntimeAttempt.prefixState A prepass i
  let obj := rspMarkedCounterWord (min modes.length target.keeps.val) target.tests.val target.wins.val
    target.marks.val target.failures.val target.aborted
  have hState : runLayered (markedCounterEventCircuit A prepass i M cap t P F word) (zeroState m) =
      runLayered (programFlagCircuit M cap t P F word) (Steane.onRegister P.source ψ) := by
    rw [markedCounterEventCircuit, singletonLayers_run, show ∀ (a b : Layered m) φ,
      runLayered (a ++ b) φ = runLayered b (runLayered a φ) from fun _ _ _ => List.foldl_append ..]
    rw [← Steane.onRegister_zero P.source, Steane.run_onRegister, MarkedRuntimeAttempt.prefixCircuit_run]
  dsimp only
  rw [acceptedEffect, hState, programFlagCircuit_effect M cap t P F word obj payload hPayload hPattern
    hZeroOff hFlagsOff hTargetOff hZeroSource hFlagsSource hTargetSource hTime hCap ψ effect]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : ψ x = 0
  · simp [ψ] at hx
    simp [ψ, hx]
  · apply if_congr _ rfl rfl
    have hPad : paddedBank cap (f (instantiate x word)) = paddedBank cap obj ↔ f (instantiate x word) = obj := by
      constructor
      · intro h
        have he := congrArg unpadBank h
        rw [unpadBank_paddedBank, unpadBank_paddedBank, List.take_of_length_le (hFit x hx),
          List.take_of_length_le hGoal] at he
        exact he
      · exact congrArg (paddedBank cap)
    rw [hPad, hOutput x hx]
    exact rspIndexedMarkedCounterEvent_word_iff decode C₀ d modes _ _ (tape x) _ _ i target hClock
/-- A payload observable evaluated on one exact physical counter event. -/
noncomputable def NativeMarkedCounterTrajectory.counterEffect {m k K d : ℕ}
    (X : NativeMarkedCounterTrajectory m K d) (i : ℕ) (c : SourceCounters i K d)
    (payload : Fin k ↪ Fin m) (E : Matrix (Qubits k) (Qubits k) ℂ) : ℂ :=
  ∑ x : Qubits m, if X.counts i x = c then star (X.state i x) * (embedOp E payload *ᵥ X.state i) x else 0

private theorem normSq_real (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]

private theorem acceptedEffect_identity {m k : ℕ} (payload : Fin k ↪ Fin m) (event : Fin m) (ψ : QState m) :
    (acceptedEffect payload event ψ 1).re = eventProbability event ψ := by
  simp only [acceptedEffect, eventProbability, QAlgorithms.embedOp_one, Matrix.one_mulVec, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x event = true
  · rw [if_pos h, if_pos h]
    exact normSq_real _
  · simp only [if_neg h, Complex.zero_re]

private theorem NativeMarkedCounterTrajectory.counterEffect_identity {m k K d : ℕ}
    (X : NativeMarkedCounterTrajectory m K d) (i : ℕ) (c : SourceCounters i K d) (payload : Fin k ↪ Fin m) :
    (X.counterEffect i c payload 1).re = X.mass i c := by
  simp only [NativeMarkedCounterTrajectory.counterEffect, NativeMarkedCounterTrajectory.mass, QAlgorithms.embedOp_one,
    Matrix.one_mulVec, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : X.counts i x = c
  · rw [if_pos h, if_pos h]
    exact normSq_real _
  · simp only [if_neg h, Complex.zero_re]

/-- Once the actual counter flag is coupled to its prefix payload effects,
the common-event circuit has exactly the recorded event mass and normalized
next-test effect. The separate fresh keep mixture can reuse this circuit. -/
noncomputable def NativeMarkedCounterTrajectory.counterEventCertificate {S : QFHEScheme}
    {m width k K d : ℕ} (X : NativeMarkedCounterTrajectory m K d) (i : ℕ) (c : SourceCounters i K d)
    (κ L bits : ℕ) (r : ℝ) (first second : RoundStep k) (decode : RSPFirstDecoder)
    (payload : Fin k ↪ Fin m) (placed : Fin k ↪ Fin width) (event : Fin width)
    (hDisjoint : ∀ j, placed j ≠ event) (program : Layered width)
    (hEffect : ∀ E, acceptedEffect placed event (runLayered program (zeroState width)) E = X.counterEffect i c payload E) :
    SourceCounterEventCircuit S κ L bits r (X.mass i c)
      ((X.counterEffect i c payload (sampledSourceWinEffect S κ L (bits + 120) first second decode)).re / X.mass i c) 0 := by
  have hMass : eventProbability event (runLayered program (zeroState width)) = X.mass i c := by
    rw [← acceptedEffect_identity placed, hEffect, X.counterEffect_identity i c payload]
  exact { payloadWidth := k
          prefixWidth := width
          first := first
          second := second
          decode := decode
          anchor := 0
          axes := fun _ => Z
          active := false
          payload := placed
          event := event
          disjoint := hDisjoint
          program := program
          eventMass := hMass
          winRate := by rw [conditionalEffect, hMass, hEffect, Complex.div_ofReal_re]
          failureRate := rfl }

end

end QSampVerif.HNTest
