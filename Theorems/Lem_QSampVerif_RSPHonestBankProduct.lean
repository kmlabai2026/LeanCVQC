import Theorems.Lem_QSampVerif_RSPHonestScheduleSupport

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer
open BoundedStackExecution Turing
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

private theorem relocated_reportLength {n m : ℕ} (offset : ℕ) (fits : offset + n ≤ m) (step : RoundStep n) :
    (relocateStep offset fits step).outW.length = step.outW.length := List.length_map _

/-- Classical report coordinates of a contiguous relocation, in their original order. -/
def relocateReport {n m : ℕ} (offset : ℕ) (fits : offset + n ≤ m) (step : RoundStep n)
    (a : Qubits step.outW.length) : Qubits (relocateStep offset fits step).outW.length :=
  a ∘ Fin.cast (relocated_reportLength offset fits step)

theorem relocateReport_words {n m : ℕ} (offset : ℕ) (fits : offset + n ≤ m) (step : RoundStep n)
    (a : Qubits step.outW.length) : List.ofFn (relocateReport offset fits step a) = List.ofFn a := by
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_ofFn, relocated_reportLength]
  · intro i hi hj
    rw [List.getElem_ofFn, List.getElem_ofFn]
    rfl

/-- Relocating a measured round onto one bank acts on that bank's state and
leaves any independent spectator amplitudes unchanged. -/
theorem relocate_project_product {n m : ℕ} (offset : ℕ) (fits : offset + n ≤ m) (step : RoundStep n)
    (msg : Str) (state : QState n) (rest : QState m) (a : Qubits step.outW.length)
    (hRest : ∀ (x : Qubits m) (y : Qubits n), rest (Steane.replaceBits (wireOffset offset fits) x y) = rest x) :
    let e := wireOffset offset fits
    let moved := relocateStep offset fits step
    let seed : QState m := fun x => state (x ∘ e) * rest x
    NativeFixedTranscript.response (some moved) msg seed (relocateReport offset fits step a) =
      fun x => NativeFixedTranscript.response (some step) msg state a (x ∘ e) * rest x := by
  let e := wireOffset offset fits
  let moved := relocateStep offset fits step
  have hLen : moved.outW.length = step.outW.length := relocated_reportLength offset fits step
  let seed : QState m := fun x => state (x ∘ e) * rest x
  funext x
  have hRun : runLayered moved.circ (loadX moved.inW (padEnc msg) seed) x =
      runLayered step.circ (loadX step.inW (padEnc msg) state) (x ∘ e) * rest x := by
    rw [relocateStep_response]
    have hFiber : (fun y => seed (Steane.replaceBits e x y)) = rest x • state := by
      funext y
      have hSub : Steane.replaceBits e x y ∘ e = y := funext (Steane.replaceBits_inside _ _ _)
      change state (Steane.replaceBits e x y ∘ e) * rest (Steane.replaceBits e x y) = rest x * state y
      rw [hSub, hRest]
      exact mul_comm _ _
    rw [hFiber]
    have hLoad : loadX step.inW (padEnc msg) (rest x • state) = rest x • loadX step.inW (padEnc msg) state := rfl
    rw [hLoad, Steane.runLayered_smul]
    exact mul_comm _ _
  have hProj : (∀ j, x (moved.outW.get j) = relocateReport offset fits step a j) ↔
      (∀ j : Fin step.outW.length, (x ∘ e) (step.outW.get j) = a j) := by
    have hAt (j : Fin moved.outW.length) : x (moved.outW.get j) = (x ∘ e) (step.outW.get (Fin.cast hLen j)) := by
      change x ((step.outW.map e)[j.val]) = x (e step.outW[(Fin.cast hLen j).val])
      simp only [List.getElem_map, Fin.val_cast]
    constructor
    · intro h j
      have hj := h (Fin.cast hLen.symm j)
      rw [hAt] at hj
      simpa only [relocateReport, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] using hj
    · intro h j
      rw [hAt]
      exact h (Fin.cast hLen j)
  change project moved.outW (relocateReport offset fits step a)
    (runLayered moved.circ (loadX moved.inW (padEnc msg) seed)) x =
      project step.outW a (runLayered step.circ (loadX step.inW (padEnc msg) state)) (x ∘ e) * rest x
  unfold project
  rw [if_congr hProj hRun rfl]
  split <;> simp

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
variable {r : ℕ} (d : HonestRSPSchedule r)

/-- The two local source steps, indexed in each attempt's chronological order. -/
def HonestRSPSchedule.localStep (j : Fin 2) : RoundStep d.attempt.n :=
  d.attempt.steps.get (Fin.cast d.twoRounds.symm j)

/-- The exact physical step lookup at each source attempt and slot. -/
theorem HonestRSPSchedule.source_lookup (i : Fin d.attempts) (j : Fin 2) :
    (d.prover A).steps[2 * i.val + j.val]? = some
      (relocateStep (d.attemptOffset A i.val) (d.attemptAmbient A i) (d.localStep j)) := by
  let row (k : Fin d.attempts) := d.attempt.steps.map
    (relocateStep (d.attemptOffset A k.val) (d.attemptAmbient A k))
  let slots := List.finRange d.attempts
  have hi : i.val < slots.length := by simpa only [slots, List.length_finRange] using i.isLt
  have hLen (l : List (Fin d.attempts)) : (l.flatMap row).length = 2 * l.length := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.flatMap_cons, List.length_append, row, List.length_map, d.twoRounds, ih, List.length_cons]
      omega
  have hSplit : slots = slots.take i.val ++ slots[i.val] :: slots.drop (i.val + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hAt : slots[i.val] = i := by
    apply Fin.ext
    simp [slots]
  have hPrefix : ((slots.take i.val).flatMap row).length = 2 * i.val := by
    rw [hLen, List.length_take, Nat.min_eq_left hi.le]
  have hRow : (row i).length = 2 := by simp only [row, List.length_map, d.twoRounds]
  have hBefore : 2 * i.val + j.val < (d.sourceSteps A).length := by
    rw [d.sourceSteps_length A]
    have h := i.isLt
    have hj := j.isLt
    omega
  change 2 * i.val + j.val < (slots.flatMap row).length at hBefore
  change ((slots.flatMap row) ++ [d.tag.step A])[2 * i.val + j.val]? = _
  rw [List.getElem?_append_left hBefore]
  rw [hSplit, hAt, List.flatMap_append, List.flatMap_cons, List.getElem?_append_right (by omega), hPrefix,
    show 2 * i.val + j.val - 2 * i.val = j.val from by omega,
    List.getElem?_append_left (by rw [hRow]; exact j.isLt)]
  rw [List.getElem?_eq_getElem (by rw [hRow]; exact j.isLt)]
  change some ((d.attempt.steps.map (relocateStep (d.attemptOffset A i.val) (d.attemptAmbient A i)))[j.val]) = _
  simp only [List.getElem_map, HonestRSPSchedule.localStep, List.get_eq_getElem]
  rfl

/-- Product of the independent attempt banks, with zero on every unused
physical coordinate of the persistent register. -/
def HonestRSPSchedule.bankState (states : Fin d.attempts → QState d.attempt.n) : QState (d.tag.width A) := fun x =>
  (∏ i, states i (x ∘ d.attemptWire A i)) *
    if ∀ j, (¬∃ i k, d.attemptWire A i k = j) → x j = false then 1 else 0

/-- The scheduled prover begins in the product of fresh attempt banks. -/
theorem HonestRSPSchedule.bankState_zero :
    d.bankState A (fun _ => zeroState d.attempt.n) = zeroState (d.tag.width A) := by
  funext x
  by_cases hx : x = (fun _ => false)
  · subst x
    simp [HonestRSPSchedule.bankState, zeroState, Function.comp_def]
  · rw [zeroState, if_neg hx]
    unfold HonestRSPSchedule.bankState
    by_cases hOutside : ∀ j, (¬∃ i k, d.attemptWire A i k = j) → x j = false
    · have hSome : ∃ i : Fin d.attempts, (x ∘ d.attemptWire A i) ≠ (fun _ => false) := by
        by_contra h
        apply hx
        funext j
        by_cases hInside : ∃ i k, d.attemptWire A i k = j
        · obtain ⟨i, k, rfl⟩ := hInside
          have hi : x ∘ d.attemptWire A i = (fun _ => false) := by
            by_contra hn
            exact h ⟨i, hn⟩
          exact congrFun hi k
        · exact hOutside j hInside
      obtain ⟨i, hi⟩ := hSome
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [zeroState, if_neg hi, zero_mul]
    · simp only [if_neg hOutside, mul_zero]

/-- Each actual attempt round updates exactly its own factor, including the
literal projected reply. -/
theorem HonestRSPSchedule.bankState_response (states : Fin d.attempts → QState d.attempt.n)
    (i : Fin d.attempts) (step : RoundStep d.attempt.n) (msg : Str) (a : Qubits step.outW.length) :
    let moved := relocateStep (d.attemptOffset A i.val) (d.attemptAmbient A i) step
    NativeFixedTranscript.response (some moved) msg (d.bankState A states)
      (relocateReport (d.attemptOffset A i.val) (d.attemptAmbient A i) step a) =
        d.bankState A (Function.update states i (NativeFixedTranscript.response (some step) msg (states i) a)) := by
  let rest (x : Qubits (d.tag.width A)) :=
    (∏ j ∈ (Finset.univ : Finset (Fin d.attempts)).erase i, states j (x ∘ d.attemptWire A j)) *
      if ∀ j, (¬∃ a b, d.attemptWire A a b = j) → x j = false then 1 else 0
  have hRest (x : Qubits (d.tag.width A)) (y : Qubits d.attempt.n) :
      rest (Steane.replaceBits (d.attemptWire A i) x y) = rest x := by
    have hProd :
        (∏ j ∈ (Finset.univ : Finset (Fin d.attempts)).erase i,
          states j (Steane.replaceBits (d.attemptWire A i) x y ∘ d.attemptWire A j)) =
        ∏ j ∈ (Finset.univ : Finset (Fin d.attempts)).erase i, states j (x ∘ d.attemptWire A j) := by
      apply Finset.prod_congr rfl
      intro j hj
      congr 1
      funext k
      exact Steane.replaceBits_outside _ _ _ _ (fun ⟨l, hl⟩ =>
        d.attemptWire_disjoint A i j (Finset.ne_of_mem_erase hj).symm l k hl)
    have hBit (j : Fin (d.tag.width A)) (hj : ¬∃ a b, d.attemptWire A a b = j) :
        Steane.replaceBits (d.attemptWire A i) x y j = x j :=
      Steane.replaceBits_outside _ _ _ _ (fun ⟨k, hk⟩ => hj ⟨i, k, hk⟩)
    unfold rest
    rw [hProd]
    congr 1
    apply if_congr _ rfl rfl
    exact ⟨fun h j hj => (hBit j hj).symm.trans (h j hj), fun h j hj => (hBit j hj).trans (h j hj)⟩
  have hStart : d.bankState A states = fun x => states i (x ∘ d.attemptWire A i) * rest x := by
    funext x
    unfold HonestRSPSchedule.bankState rest
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_assoc]
  dsimp only
  rw [hStart]
  trans (fun x => NativeFixedTranscript.response (some step) msg (states i) a (x ∘ d.attemptWire A i) * rest x)
  · exact relocate_project_product (d.attemptOffset A i.val) (d.attemptAmbient A i) step msg (states i) rest a hRest
  let updated := NativeFixedTranscript.response (some step) msg (states i) a
  funext x
  have hProd : (∏ j ∈ (Finset.univ : Finset (Fin d.attempts)).erase i,
      (Function.update states i updated) j (x ∘ d.attemptWire A j)) =
      ∏ j ∈ (Finset.univ : Finset (Fin d.attempts)).erase i, states j (x ∘ d.attemptWire A j) := by
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  change updated (x ∘ d.attemptWire A i) * rest x = d.bankState A (Function.update states i updated) x
  unfold HonestRSPSchedule.bankState rest
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, hProd, mul_assoc]

end

end QSampVerif.HNTest.NativeMeasurement
