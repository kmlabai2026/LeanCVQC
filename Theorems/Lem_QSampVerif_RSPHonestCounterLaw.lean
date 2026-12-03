import Theorems.Lem_QSampVerif_RSPHonestBankMass
import Theorems.Lem_QSampVerif_RSPPhysicalPrefixReplay
import Theorems.Lem_QSampVerif_RSPHonestRoundedConcentration

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open BoundedStackExecution Turing
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

private theorem filter_range_card (f : ℕ → Bool) (n : ℕ) :
    ((List.range n).filter f).length = ∑ i : Fin n, (f i.val).toNat := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ← ih]
    cases h : f n <;> simp [h]

variable {S : QFHEScheme} {κ L bits : ℕ}

/-- The three observable counter events retain neither the private decoded
label nor the physical outcome array. -/
def rspOutcomeClass (C₀ d : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (replies : ℕ → Str × Str) (i : ℕ) : Fin 3 :=
  if rspIndexedChoice C₀ modes.length d coins i then 0 else
    if rspIndexedWin decode C₀ d modes coins replies i then 2 else 1

private theorem rsp_class_keep (C₀ d : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (replies : ℕ → Str × Str) (i : ℕ) :
    rspIdealKeep (rspOutcomeClass C₀ d modes decode coins replies i) =
      (rspIndexedChoice C₀ modes.length d coins i).toNat := by
  unfold rspOutcomeClass
  cases rspIndexedChoice C₀ modes.length d coins i
  · cases rspIndexedWin decode C₀ d modes coins replies i <;> simp only [Bool.false_eq_true, if_false,
      if_true, Bool.toNat_false, Nat.cast_zero] <;> rfl
  · simp only [if_true, Bool.toNat_true, Nat.cast_one]
    rfl

private theorem rsp_class_deficit (C₀ d : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (replies : ℕ → Str × Str) (i : ℕ) (ω : ℝ) :
    rspIdealDeficit ω (rspOutcomeClass C₀ d modes decode coins replies i) =
      ω * (!(rspIndexedChoice C₀ modes.length d coins i)).toNat - (rspIndexedWin decode C₀ d modes coins replies i).toNat := by
  unfold rspOutcomeClass
  cases h : rspIndexedChoice C₀ modes.length d coins i
  · cases rspIndexedWin decode C₀ d modes coins replies i <;> simp [rspIdealDeficit]
  · have hk : rspChoosePreparation C₀ modes.length d (coins i).keep = true := h
    have hw : rspIndexedWin decode C₀ d modes coins replies i = false := by
      simp [rspIndexedWin, rspIndexedRequest, rspAttemptRequestAtCount, hk]
    simp [rspIdealDeficit, hw]

/-- Exact equivalence of the literal replayed checks and the three-event
retention/deficit test used in the source concentration bound. -/
theorem rspIndexedChecks_iff (C₀ d : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (replies : ℕ → Str × Str) (N : ℕ)
    (hCal : 0 < rspCalibrationNumerator C₀ modes.length d) :
    let ω := (22 + Real.sqrt 2) / 24
    let z (i : Fin N) := rspOutcomeClass C₀ d modes decode coins replies i.val
    rspAttemptChecks C₀ d modes.length (rspIndexedLog decode C₀ d modes coins replies N) = true ↔
      (modes.length : ℝ) ≤ (∑ i, rspIdealKeep (z i)) ∧
        (∑ i, rspIdealDeficit ω (z i)) ≤ rspScoreTolerance C₀ modes.length d * rspAttemptCount C₀ modes.length d := by
  let ω := (22 + Real.sqrt 2) / 24
  let z (i : Fin N) := rspOutcomeClass C₀ d modes decode coins replies i.val
  let log := rspIndexedLog decode C₀ d modes coins replies N
  let choose := rspIndexedChoice C₀ modes.length d coins
  let win := rspIndexedWin decode C₀ d modes coins replies
  have hKept : log.retained.length = min modes.length (∑ i : Fin N, (choose i.val).toNat) := by
    simp only [log, rspIndexedLog, rspKeptIndices, List.length_reverse, List.length_map, List.length_take]
    exact congrArg (min modes.length) (filter_range_card choose N)
  have hTests : log.tests = ∑ i : Fin N, (!(choose i.val)).toNat := filter_range_card (fun i => !(choose i)) N
  have hWins : log.wins = ∑ i : Fin N, (win i.val).toNat := filter_range_card win N
  have hCount : (∑ i, rspIdealKeep (z i)) = ((∑ i : Fin N, (choose i.val).toNat : ℕ) : ℝ) := by
    simp only [z, rsp_class_keep, Nat.cast_sum, choose]
  have hDeficit : (∑ i, rspIdealDeficit ω (z i)) = ω * log.tests - log.wins := by
    simp only [z, rsp_class_deficit, Finset.sum_sub_distrib, ← Finset.mul_sum, hTests, hWins, Nat.cast_sum, choose, win]
  change rspAttemptChecks C₀ d modes.length log = true ↔ _
  rw [rspAttemptChecks_iff C₀ d modes.length log hCal, hKept, hCount, hDeficit]
  rw [le_min_iff, Nat.cast_le]
  simp only [le_refl, true_and]
  rfl

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
variable {r : ℕ} (d : HonestRSPSchedule r)

private def localReply (reports : Fin d.attempts → d.AttemptOutcome) (i : Fin d.attempts) : Str × Str :=
  (List.ofFn (reports i).1, List.ofFn (reports i).2)

/-- The chronological literal reply pairs of the honest attempts. -/
def rawAttemptReplies (reports : Fin d.attempts → d.AttemptOutcome) : List (Str × Str) :=
  (List.finRange d.attempts).map (localReply d reports)

theorem rawAttemptReplies_get (reports : Fin d.attempts → d.AttemptOutcome) (i : Fin d.attempts) :
    (rawAttemptReplies d reports).getD i.val ([], []) = (List.ofFn (reports i).1, List.ofFn (reports i).2) := by
  have hi : i.val < (rawAttemptReplies d reports).length := by
    simpa only [rawAttemptReplies, List.length_map, List.length_finRange] using i.isLt
  rw [List.getD_eq_getElem _ _ hi]
  have hEntry : ((List.finRange d.attempts).map (localReply d reports))[i.val]'(by
    simpa only [List.length_map, List.length_finRange] using i.isLt) = localReply d reports i := by
    rw [List.getElem_map, List.getElem_finRange]
    exact congrArg (localReply d reports) (Fin.ext rfl)
  exact hEntry

private theorem pair_flatten {J : Type*} (l : List J) (read : J → Str × Str) :
    rspCompletedReplies (l.flatMap fun i => [(read i).1, (read i).2]) = l.map read := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, rspCompletedReplies, ih, List.map_cons]

/-- In the product coordinates, both literal reports go into exactly the
same private attempt record used by the original verifier. -/
theorem HonestRSPSchedule.sourcePaths_log (S : QFHEScheme) (κ L bits C₀ depth : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) (messages : ℕ → Str)
    (reports : Fin d.attempts → d.AttemptOutcome) :
    let raw := (pathTranscript (d.prover A) messages 0 (2 * d.attempts) (d.sourcePaths A reports)).map Prod.snd
    rspVerifierPrefixLog S κ L bits C₀ depth modes decode tape raw =
      rspIndexedLog decode C₀ depth modes (fun i => rspAttemptCoinsAt S κ L bits i tape)
        (fun i => (rawAttemptReplies d reports).getD i ([], [])) d.attempts := by
  let path := d.sourcePaths A reports
  let raw := (pathTranscript (d.prover A) messages 0 (2 * d.attempts) path).map Prod.snd
  have hLen : raw.length = 2 * d.attempts := by simp [raw, pathTranscript_length]
  have hRaw : rspCompletedReplies raw = rawAttemptReplies d reports := by
    have hWords := d.sourcePath_transcript A messages reports 0 d.attempts (by omega)
    change (pathTranscript (d.prover A) messages 0 (2 * d.attempts) path) = _ at hWords
    unfold raw
    rw [hWords, List.map_flatMap]
    simp only [Nat.zero_add, List.map_cons, List.map_nil, Fin.eta]
    change rspCompletedReplies ((List.finRange d.attempts).flatMap fun i =>
      [(localReply d reports i).1, (localReply d reports i).2]) = _
    exact pair_flatten _ _
  change rspVerifierPrefixLog S κ L bits C₀ depth modes decode tape raw = _
  rw [rspVerifierPrefixLog_eq_indexed, hRaw, hLen, Nat.mul_comm 2, Nat.mul_div_cancel _ (by decide : 0 < 2)]

private theorem outcome_pushforward {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype K]
    [DecidableEq K]
    (label : I → J → K) (weight : I → J → ℝ) (event : (I → K) → Bool) :
    (∑ a : I → J, if event (fun i => label i (a i)) then ∏ i, weight i (a i) else 0) =
      ∑ b : I → K, if event b then
        ∏ i, ∑ a : J, if label i a = b i then weight i a else 0 else 0 := by
  let indicator (b : I → K) (a : I → J) := if event b then ∏ i, (if label i (a i) = b i then weight i (a i) else 0) else 0
  have hRight (b : I → K) : (if event b then ∏ i, ∑ a : J, if label i a = b i then weight i a else 0 else 0) =
      ∑ a, indicator b a := by
    unfold indicator
    by_cases h : event b = true
    · simp only [if_pos h]
      exact Fintype.prod_sum _
    · simp only [if_neg h, Finset.sum_const_zero]
  simp_rw [hRight]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  let valid (i : I) := label i (a i)
  rw [Finset.sum_eq_single valid]
  · simp only [indicator, valid, if_true]
  · intro b _ hb
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
    have hf : label i (a i) ≠ b i := fun he => hi he.symm
    unfold indicator
    split
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), if_neg hf, zero_mul]
    · rfl
  · simp

def observedClass (C₀ depth : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (i : Fin d.attempts) (a : d.AttemptOutcome) : Fin 3 :=
  rspOutcomeClass C₀ depth modes decode coins (fun _ => (List.ofFn a.1, List.ofFn a.2)) i.val

private theorem localClass_eq (C₀ depth : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reports : Fin d.attempts → d.AttemptOutcome) (i : Fin d.attempts) :
    rspOutcomeClass C₀ depth modes decode coins (fun j => (rawAttemptReplies d reports).getD j ([], [])) i.val =
      observedClass d C₀ depth modes decode coins i (reports i) := by
  have hPair := rawAttemptReplies_get d reports i
  unfold observedClass rspOutcomeClass rspIndexedWin
  simp only [hPair]

/-- On a fixed private tape, the original rejection event for source counters
has the exact product law of the observed three-way local attempt events. -/
theorem HonestRSPSchedule.fixedTape_counter_rejection (S : QFHEScheme) (κ L bits C₀ depth : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str)
    (hAttempts : d.attempts = rspAttemptCount C₀ modes.length depth)
    (hCal : 0 < rspCalibrationNumerator C₀ modes.length depth) :
    let messages := rspIndexedMessage S κ L bits C₀ depth modes tape
    let coins := fun i => rspAttemptCoinsAt S κ L bits i tape
    let N := d.attempts
    let omega := (22 + Real.sqrt 2) / 24
    let delta := rspScoreTolerance C₀ modes.length depth
    let localMass (i : Fin N) (b : Fin 3) :=
      ∑ a : d.AttemptOutcome, if observedClass d C₀ depth modes decode coins i a = b then
        bornWeight (d.attemptState messages (fun _ => a) i (zeroState d.attempt.n)) else 0
    runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes decode tape
      (fun log => !(rspAttemptChecks C₀ depth modes.length log))) (d.prover A) (2 * N) (some [true]) =
      ∑ b : Fin N → Fin 3, if delta * N < ∑ i, rspIdealDeficit omega (b i) ∨
          (∑ i, rspIdealKeep (b i)) < (modes.length : ℝ) then ∏ i, localMass i (b i) else 0 := by
  let messages := rspIndexedMessage S κ L bits C₀ depth modes tape
  let coins := fun i => rspAttemptCoinsAt S κ L bits i tape
  let N := d.attempts
  let omega := (22 + Real.sqrt 2) / 24
  let delta := rspScoreTolerance C₀ modes.length depth
  let check (log : RSPAttemptLog) := !(rspAttemptChecks C₀ depth modes.length log)
  let reject (b : Fin N → Fin 3) := decide (delta * N < (∑ i, rspIdealDeficit omega (b i)) ∨
    (∑ i, rspIdealKeep (b i)) < (modes.length : ℝ))
  let label : Fin N → d.AttemptOutcome → Fin 3 := observedClass d C₀ depth modes decode coins
  let weight (i : Fin N) (a : d.AttemptOutcome) :=
    bornWeight (d.attemptState messages (fun _ => a) i (zeroState d.attempt.n))
  have hRounds : 2 * N ≤ 2 * rspAttemptCount C₀ modes.length depth := by rw [show N = _ from hAttempts]
  have hPaths := rspPrefixTapeParty_eq_paths S κ L bits C₀ depth r modes decode tape check (d.prover A) (2 * N) hRounds
  change runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes decode tape check) (d.prover A) (2 * N) (some [true]) =
    ∑ b : Fin N → Fin 3, if delta * N < (∑ i, rspIdealDeficit omega (b i)) ∨
      (∑ i, rspIdealKeep (b i)) < (modes.length : ℝ) then
        ∏ i, ∑ a, if label i a = b i then weight i a else 0 else 0
  rw [hPaths]
  have hReject (b : Fin N → Fin 3) : (reject b = true) ↔ delta * N < (∑ i, rspIdealDeficit omega (b i)) ∨
      (∑ i, rspIdealKeep (b i)) < (modes.length : ℝ) := by simp [reject]
  simp_rw [← hReject]
  refine Eq.trans ?_ (outcome_pushforward label weight reject)
  let expr (a : Path (d.prover A) 0 (2 * N)) : ℝ :=
    if check (rspVerifierPrefixLog S κ L bits C₀ depth modes decode tape
      ((pathTranscript (d.prover A) messages 0 (2 * N) a).map Prod.snd)) then
      bornWeight (pathState (d.prover A) messages 0 (2 * N) a (zeroState (d.prover A).n)) else 0
  change (∑ a, expr a) = _
  rw [← (d.sourcePaths A).sum_comp expr]
  apply Finset.sum_congr rfl
  intro a _
  have hCheck := rspIndexedChecks_iff C₀ depth modes decode coins
    (fun i => (rawAttemptReplies d a).getD i ([], [])) N hCal
  have hClasses (i : Fin N) : rspOutcomeClass C₀ depth modes decode coins
      (fun j => (rawAttemptReplies d a).getD j ([], [])) i.val = label i (a i) :=
    localClass_eq d C₀ depth modes decode coins a i
  dsimp only at hCheck
  simp only [hClasses, ← hAttempts] at hCheck
  have hState : bornWeight (pathState (d.prover A) messages 0 (2 * N) (d.sourcePaths A a) (zeroState (d.prover A).n)) =
      ∏ i, weight i (a i) := d.sourcePaths_bornWeight A messages a
  unfold expr
  rw [d.sourcePaths_log A S κ L bits C₀ depth modes decode tape messages a, hState]
  have hReject' : (check (rspIndexedLog decode C₀ depth modes coins (fun i => (rawAttemptReplies d a).getD i ([], [])) N) = true) ↔
      (reject (fun i => label i (a i)) = true) := by
    rw [hReject]
    simp only [check, Bool.not_eq_true', ← Bool.not_eq_true, hCheck, not_and_or, not_le]
    exact or_comm
  exact if_congr hReject' rfl rfl

end

end QSampVerif.HNTest.NativeMeasurement
