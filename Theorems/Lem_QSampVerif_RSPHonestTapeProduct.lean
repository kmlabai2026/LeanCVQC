import Theorems.Lem_QSampVerif_RSPHonestBankProduct

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer NativeFixedTranscript
open BoundedStackExecution Turing

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
variable {r : ℕ} (d : HonestRSPSchedule r)

abbrev HonestRSPSchedule.AttemptOutcome := Qubits (d.localStep 0).outW.length × Qubits (d.localStep 1).outW.length

private def transportOutcome {n : ℕ} {s t : Option (RoundStep n)} (h : s = t) (a : Outcome t) : Outcome s :=
  h.symm ▸ a

private theorem response_transportOutcome {n : ℕ} {s t : Option (RoundStep n)} (h : s = t)
    (msg : Str) (ψ : QState n) (a : Outcome t) : response s msg ψ (transportOutcome h a) = response t msg ψ a := by
  cases h
  rfl

private theorem reply_transportOutcome {n : ℕ} {s t : Option (RoundStep n)} (h : s = t) (a : Outcome t) :
    reply s (transportOutcome h a) = reply t a := by
  cases h
  rfl

private def placedOutcome (i : Fin d.attempts) (j : Fin 2) (a : Qubits (d.localStep j).outW.length) :
    Outcome (d.prover A).steps[2 * i.val + j.val]? :=
  transportOutcome (d.source_lookup A i j) (relocateReport (d.attemptOffset A i.val) (d.attemptAmbient A i) (d.localStep j) a)

private theorem placedOutcome_response (states : Fin d.attempts → QState d.attempt.n) (i : Fin d.attempts)
    (j : Fin 2) (msg : Str) (a : Qubits (d.localStep j).outW.length) :
    response (d.prover A).steps[2 * i.val + j.val]? msg (d.bankState A states) (placedOutcome A d i j a) =
      d.bankState A (Function.update states i (response (some (d.localStep j)) msg (states i) a)) := by
  calc
    _ = response (some (relocateStep (d.attemptOffset A i.val) (d.attemptAmbient A i) (d.localStep j))) msg
          (d.bankState A states) (relocateReport (d.attemptOffset A i.val) (d.attemptAmbient A i) (d.localStep j) a) :=
      response_transportOutcome (d.source_lookup A i j) msg (d.bankState A states) _
    _ = _ := d.bankState_response A states i (d.localStep j) msg a

private theorem placedOutcome_reply (i : Fin d.attempts) (j : Fin 2) (a : Qubits (d.localStep j).outW.length) :
    reply (d.prover A).steps[2 * i.val + j.val]? (placedOutcome A d i j a) = List.ofFn a := by
  calc
    _ = reply (some (relocateStep (d.attemptOffset A i.val) (d.attemptAmbient A i) (d.localStep j)))
        (relocateReport (d.attemptOffset A i.val) (d.attemptAmbient A i) (d.localStep j) a) :=
      reply_transportOutcome (d.source_lookup A i j) _
    _ = _ := relocateReport_words _ _ _ _

/-- A complete physical path through a consecutive block of source attempts,
with each response given in its local attempt coordinates. -/
def HonestRSPSchedule.sourcePath (reports : Fin d.attempts → d.AttemptOutcome) :
    (start count : ℕ) → start + count ≤ d.attempts → Path (d.prover A) (2 * start) (2 * count)
  | _, 0, _ => ()
  | start, count + 1, h =>
    let i : Fin d.attempts := ⟨start, by omega⟩
    ⟨placedOutcome A d i 0 (reports i).1, placedOutcome A d i 1 (reports i).2,
      sourcePath reports (start + 1) count (by omega)⟩

/-- The fixed verifier tape supplies both local messages for one attempt. -/
def HonestRSPSchedule.attemptState (messages : ℕ → Str) (reports : Fin d.attempts → d.AttemptOutcome)
    (i : Fin d.attempts) (start : QState d.attempt.n) : QState d.attempt.n :=
  response (some (d.localStep 1)) (messages (2 * i.val + 1))
    (response (some (d.localStep 0)) (messages (2 * i.val)) start (reports i).1) (reports i).2

/-- The physical path is the product of its prepared local states, even when
all report histories have been projected and with the actual fixed messages. -/
theorem HonestRSPSchedule.sourcePath_state (messages : ℕ → Str) (reports : Fin d.attempts → d.AttemptOutcome)
    (start count : ℕ) (h : start + count ≤ d.attempts) (initial : Fin d.attempts → QState d.attempt.n) :
    pathState (d.prover A) messages (2 * start) (2 * count) (d.sourcePath A reports start count h) (d.bankState A initial) =
      d.bankState A (fun i => if start ≤ i.val ∧ i.val < start + count then
        d.attemptState messages reports i (initial i) else initial i) := by
  induction count generalizing start initial with
  | zero =>
    have hEmpty (i : Fin d.attempts) : ¬(start ≤ i.val ∧ i.val < start + 0) := by omega
    simp only [pathState, hEmpty, if_false]
    rfl
  | succ count ih =>
    let i : Fin d.attempts := ⟨start, by omega⟩
    let s := response (some (d.localStep 0)) (messages (2 * start)) (initial i) (reports i).1
    let t := d.attemptState messages reports i (initial i)
    change pathState (d.prover A) messages (2 * start + 1 + 1) (2 * count)
      (d.sourcePath A reports (start + 1) count (by omega))
      (response (d.prover A).steps[2 * start + 1]? (messages (2 * start + 1))
        (response (d.prover A).steps[2 * start]? (messages (2 * start)) (d.bankState A initial)
          (placedOutcome A d i 0 (reports i).1)) (placedOutcome A d i 1 (reports i).2)) = _
    rw [show response (d.prover A).steps[2 * start]? (messages (2 * start)) (d.bankState A initial)
      (placedOutcome A d i 0 (reports i).1) = d.bankState A (Function.update initial i s) from
        placedOutcome_response A d initial i 0 _ _]
    rw [show response (d.prover A).steps[2 * start + 1]? (messages (2 * start + 1))
      (d.bankState A (Function.update initial i s)) (placedOutcome A d i 1 (reports i).2) =
        d.bankState A (Function.update initial i t) from by
      rw [show response (d.prover A).steps[2 * start + 1]? (messages (2 * start + 1))
        (d.bankState A (Function.update initial i s)) (placedOutcome A d i 1 (reports i).2) = _ from
        placedOutcome_response A d (Function.update initial i s) i 1 _ _]
      rw [Function.update_self, Function.update_idem]
      rfl]
    change pathState (d.prover A) messages (2 * (start + 1)) (2 * count)
      (d.sourcePath A reports (start + 1) count (by omega)) (d.bankState A (Function.update initial i t)) = _
    rw [ih (start + 1) (by omega) (Function.update initial i t)]
    apply congrArg (d.bankState A)
    funext j
    by_cases hj : j = i
    · subst j
      simp only [i, Function.update_self, Nat.le_refl, true_and]
      rw [if_neg (by omega), if_pos (by omega)]
    · rw [Function.update_of_ne hj]
      have hNe : j.val ≠ start := fun he => hj (Fin.ext he)
      have hSame : (start + 1 ≤ j.val ∧ j.val < start + 1 + count) ↔
          (start ≤ j.val ∧ j.val < start + (count + 1)) := by omega
      rw [if_congr hSame rfl rfl]

/-- The paired product retains the exact ordered words from both source
replies, with no local decoding in the prover. -/
theorem HonestRSPSchedule.sourcePath_transcript (messages : ℕ → Str) (reports : Fin d.attempts → d.AttemptOutcome)
    (start count : ℕ) (h : start + count ≤ d.attempts) :
    pathTranscript (d.prover A) messages (2 * start) (2 * count) (d.sourcePath A reports start count h) =
      (List.finRange count).flatMap (fun j =>
        let i : Fin d.attempts := ⟨start + j.val, by have hj := j.isLt; omega⟩
        [(messages (2 * i.val), List.ofFn (reports i).1), (messages (2 * i.val + 1), List.ofFn (reports i).2)]) := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    let i : Fin d.attempts := ⟨start, by omega⟩
    change (messages (2 * start), reply (d.prover A).steps[2 * start]? (placedOutcome A d i 0 (reports i).1)) ::
      (messages (2 * start + 1), reply (d.prover A).steps[2 * start + 1]? (placedOutcome A d i 1 (reports i).2)) ::
        pathTranscript (d.prover A) messages (2 * (start + 1)) (2 * count)
          (d.sourcePath A reports (start + 1) count (by omega)) = _
    rw [show reply (d.prover A).steps[2 * start]? (placedOutcome A d i 0 (reports i).1) = _ from
      placedOutcome_reply A d i 0 _, show reply (d.prover A).steps[2 * start + 1]?
        (placedOutcome A d i 1 (reports i).2) = _ from placedOutcome_reply A d i 1 _, ih (start + 1) (by omega)]
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    simp only [List.cons_append, List.nil_append]
    congr 2
    apply congrArg (List.flatMap · (List.finRange count))
    funext j
    have hi : (⟨start + 1 + j.val, by have hj := j.isLt; omega⟩ : Fin d.attempts) =
        ⟨start + j.succ.val, by have hj := j.isLt; omega⟩ := Fin.ext (by simp; omega)
    have hVal : start + 1 + j.val = start + j.succ.val := congrArg Fin.val hi
    simp only [hVal]

private theorem transportOutcome_bijective {n : ℕ} {s t : Option (RoundStep n)} (h : s = t) :
    Function.Bijective (transportOutcome h) := by
  cases h
  exact Function.bijective_id

private theorem placedOutcome_bijective (i : Fin d.attempts) (j : Fin 2) :
    Function.Bijective (placedOutcome A d i j) := by
  let s := d.localStep j
  let base := d.attemptOffset A i.val
  let fits := d.attemptAmbient A i
  have hLen : (relocateStep base fits s).outW.length = s.outW.length := List.length_map _
  have hLocal : Function.Bijective (relocateReport base fits s) := by
    constructor
    · intro u v he
      exact List.ofFn_injective ((relocateReport_words base fits s u).symm.trans
        ((congrArg List.ofFn he).trans (relocateReport_words base fits s v)))
    · intro u
      refine ⟨u ∘ Fin.cast hLen.symm, ?_⟩
      funext k
      simp only [relocateReport, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
  exact (transportOutcome_bijective (d.source_lookup A i j)).comp hLocal

private theorem sourcePath_congr (a b : Fin d.attempts → d.AttemptOutcome)
    (start count : ℕ) (h : start + count ≤ d.attempts)
    (hEq : ∀ j : Fin d.attempts, start ≤ j.val → j.val < start + count → a j = b j) :
    d.sourcePath A a start count h = d.sourcePath A b start count h := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    let i : Fin d.attempts := ⟨start, by omega⟩
    have hi := hEq i (by exact le_rfl) (by change start < start + (count + 1); omega)
    have hTail := ih (start + 1) (by omega) (fun j hj hj' => hEq j (by omega) (by omega))
    change (placedOutcome A d i 0 (a i).1, placedOutcome A d i 1 (a i).2,
      d.sourcePath A a (start + 1) count (by omega)) =
      (placedOutcome A d i 0 (b i).1, placedOutcome A d i 1 (b i).2,
        d.sourcePath A b (start + 1) count (by omega))
    rw [hi, hTail]

private theorem sourcePath_response_eq (a b : Fin d.attempts → d.AttemptOutcome)
    (start count : ℕ) (h : start + count ≤ d.attempts)
    (hEq : d.sourcePath A a start count h = d.sourcePath A b start count h)
    (j : Fin d.attempts) (hLo : start ≤ j.val) (hHi : j.val < start + count) : a j = b j := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    let i : Fin d.attempts := ⟨start, by omega⟩
    change (placedOutcome A d i 0 (a i).1, placedOutcome A d i 1 (a i).2,
      d.sourcePath A a (start + 1) count (by omega)) =
      (placedOutcome A d i 0 (b i).1, placedOutcome A d i 1 (b i).2,
        d.sourcePath A b (start + 1) count (by omega)) at hEq
    by_cases hJ : j.val = start
    · have hj : j = i := Fin.ext hJ
      rw [hj]
      exact Prod.ext ((placedOutcome_bijective A d i 0).1 (congrArg Prod.fst hEq))
        ((placedOutcome_bijective A d i 1).1 (congrArg (fun p => p.2.1) hEq))
    · exact ih (start + 1) (by omega) (congrArg (fun p => p.2.2) hEq) (by omega) (by omega)

private theorem sourcePath_surjective (start count : ℕ) (h : start + count ≤ d.attempts) :
    Function.Surjective (fun a => d.sourcePath A a start count h) := by
  induction count generalizing start with
  | zero => rintro ⟨⟩; exact ⟨fun _ => (fun _ => false, fun _ => false), rfl⟩
  | succ count ih =>
    rintro ⟨u, v, tail⟩
    let i : Fin d.attempts := ⟨start, by omega⟩
    obtain ⟨ua, hu⟩ := (placedOutcome_bijective A d i 0).2 u
    obtain ⟨va, hv⟩ := (placedOutcome_bijective A d i 1).2 v
    obtain ⟨a, ha⟩ := ih (start + 1) (by omega) tail
    let b := Function.update a i (ua, va)
    have hTail : d.sourcePath A b (start + 1) count (by omega) = tail := by
      rw [← ha]
      apply sourcePath_congr
      intro j hj _
      have hNe : j ≠ i := by intro hji; subst j; change start + 1 ≤ start at hj; omega
      exact Function.update_of_ne hNe ..
    refine ⟨b, ?_⟩
    change (placedOutcome A d i 0 (b i).1, placedOutcome A d i 1 (b i).2,
      d.sourcePath A b (start + 1) count (by omega)) = (u, v, tail)
    simp only [b, Function.update_self, hu, hv, hTail]

/-- Every literal source-prefix path is represented by one genuine pair of
local reports for each independently allocated attempt. -/
def HonestRSPSchedule.sourcePaths : (Fin d.attempts → d.AttemptOutcome) ≃ Path (d.prover A) 0 (2 * d.attempts) :=
  Equiv.ofBijective (fun a => d.sourcePath A a 0 d.attempts (by omega))
    ⟨fun a b h => funext fun i => sourcePath_response_eq A d a b 0 d.attempts (by omega) h i (by omega) (by
      simpa only [Nat.zero_add] using i.isLt), sourcePath_surjective A d 0 d.attempts (by omega)⟩

end

end QSampVerif.HNTest.NativeMeasurement
