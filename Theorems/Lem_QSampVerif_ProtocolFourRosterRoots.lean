import Theorems.Lem_QSampVerif_ProtocolFourRosterChronology

set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 4200000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open Distillation TrapCode PauliBinary NativeFixedTranscript
open scoped Classical Matrix

noncomputable section

variable {v depth bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)

private abbrev Reports (n : ℕ) := Fin 3 → Fin n → ZMod 2
private abbrev History (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, FourTreeNode depth → Reports (jobs[j].resourceRows v)

private theorem job_diff_after_last (r s : Fin (rounds jobs depth))
    (hLast : (nodeIndex r).val+1 = (fourTreeNodeOrder depth).length) (hLater : r.val < s.val) : job r ≠ job s := by
  intro he
  let t := distillationRounds depth
  have ht : 0 < t := div_pos_for_round r
  have hMod : r.val%t+1 = t := hLast.trans (fourTreeNodeOrder_length depth)
  have hDiv : r.val/t = s.val/t := selectedJob_div.1 he
  have hR := Nat.mod_add_div r.val t
  have hS := Nat.mod_add_div s.val t
  rw [hDiv] at hR
  have hSmall := Nat.mod_lt s.val ht
  omega

/-- Once an original preparation job has reached its root, later Four
jobs leave its entire selected leaf bank untouched. -/
theorem columnsThrough_afterLast (raw : History v depth jobs) (r : Fin (rounds jobs depth))
    (hLast : (nodeIndex r).val+1 = (fourTreeNodeOrder depth).length) (k : ℕ)
    (hMin : r.val+1 ≤ k) (hMax : k ≤ rounds jobs depth) :
    R.columnsThrough raw k (job r) = R.columnsThrough raw (r.val+1) (job r) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hEq : k+1 = r.val+1
    · rw [hEq]
    · let s : Fin (rounds jobs depth) := ⟨k,by omega⟩
      have hLater : r.val < s.val := by change r.val < k; omega
      rw [show R.columnsThrough raw (k+1) = _ from R.columnsThrough_succ raw s,
        R.advance_other s _ _ _ (job_diff_after_last r s hLast hLater)]
      exact ih (by omega) (by omega)

/-- The global last-node checkpoint is the complete bottom-up replay of
that exact job, on its original leaf padding and private secret. -/
theorem columnsThrough_jobEnd (raw : History v depth jobs) (r : Fin (rounds jobs depth))
    (hLast : (nodeIndex r).val+1 = (fourTreeNodeOrder depth).length) :
    let j := job r
    let h := jobs[j].realCopies_of_four depth (kind_four r)
    ∀ l : Fin (4^depth), R.columnsThrough raw (rounds jobs depth) j (Fin.cast h.symm l) =
      fourTreeColumns (jobs[j].distillationOrientation v) (R.decodedCheck r) (R.originalLeafPads j) (raw j)
        (fourTreeNodeOrder depth) (fun a => R.originalColumns j (Fin.cast h.symm a)) l := by
  intro j h l
  have hEnd := R.columnsThrough_afterLast raw r hLast (rounds jobs depth) (Nat.succ_le_of_lt r.isLt) le_rfl
  rw [hEnd,R.columnsThrough_succ,R.advance_self raw r.val r j rfl h l]
  have hPrefix : (fun a => R.columnsThrough raw r.val j (Fin.cast h.symm a)) =
      fourTreeColumns (jobs[j].distillationOrientation v) (R.decodedCheck r) (R.originalLeafPads j) (raw j)
        ((fourTreeNodeOrder depth).take (nodeIndex r).val) (fun a => R.originalColumns j (Fin.cast h.symm a)) := by
    have he := R.columnsThrough_job raw r r.val le_rfl
    rw [← nodeMod r] at he
    exact funext he
  have hOrder : fourTreeNodeOrder depth = (fourTreeNodeOrder depth).take (nodeIndex r).val ++ [node r] := by
    have he := nodeOrder_split r
    rw [List.drop_of_length_le hLast.ge] at he
    exact he
  rw [hPrefix]
  conv_rhs => rw [hOrder,fourTreeColumns_append]
  rfl

/-- The actual retained root column of a scheduled job is the same
authenticated resource prepared before distillation, using the exact
original recursively replayed root pad. -/
theorem original_root_column (raw : History v depth jobs) (r : Fin (rounds jobs depth))
    (hLast : (nodeIndex r).val+1 = (fourTreeNodeOrder depth).length) :
    let j := job r
    let h := jobs[j].realCopies_of_four depth (kind_four r)
    let root : Fin (4^depth) := ⟨0,Nat.pow_pos (by decide)⟩
    ∃ c : ℂ, R.columnsThrough raw (rounds jobs depth) j (Fin.cast h.symm root) =
      c • (wordPadMatrix (distillationReplayKey (jobs[j].distillationOrientation v) (R.originalLeafPads j) 0 depth) *ᵥ
        jobs[j].plainResourceColumn v (R.originalJobSecret j) π) := by
  intro j h root
  obtain ⟨V,c,hFrame,hCheck⟩ := exists_preparationDistillationCSS jobs[j] (kind_four r) v
    (PreparationTreeKind.reportPerm v π) (R.originalJobSecret j)
  rw [flatTrapPermutation_reportPerm] at hFrame
  obtain ⟨a,ha⟩ := fourTreeColumns_honestRoot (jobs[j].distillationOrientation v) (R.decodedCheck r)
    (R.originalLeafPads j) (raw j) V c (jobs[j].plainResourceColumn v (R.originalJobSecret j) π) hFrame hCheck
  exact ⟨a,(R.columnsThrough_jobEnd raw r hLast root).trans ha⟩

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
