import Theorems.Lem_QSampVerif_ProtocolFourRosterRoots
import Theorems.Lem_QSampVerif_ProtocolFourRosterStrictMass

set_option autoImplicit false
set_option maxRecDepth 7900
set_option maxHeartbeats 3400000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open Distillation TrapCode PauliBinary NativeFixedTranscript
open scoped Classical Matrix

noncomputable section

variable {v depth bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)

private abbrev History (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, FourTreeNode depth → Fin 3 → Fin (jobs[j].resourceRows v) → ZMod 2

/-- The final chronological round for every selected non-CCZ job exists
at the public four-ary address, including rosters with unrelated jobs
interspersed among the selected four-ary jobs. -/
theorem lastRound_exists (j : Fin jobs.length) (hj : jobs[j] ≠ .ccz) (hd : 0 < depth) :
    ∃ r : Fin (rounds jobs depth), job r = j ∧ (nodeIndex r).val+1 = (fourTreeNodeOrder depth).length := by
  let index := fourPreparationJobIndices jobs
  let t := distillationRounds depth
  let node₀ : FourTreeNode depth := ⟨⟨0,hd⟩,⟨0,Nat.pow_pos (by decide)⟩⟩
  have ht : 0 < t := by
    change 0 < distillationRounds depth
    rw [← fourTreeNodeOrder_length]
    exact List.length_pos_of_mem (fourTreeNodeOrder_mem node₀)
  have hIn : j.val ∈ index := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr j.isLt,?_⟩
    rw [List.getD_eq_getElem _ _ j.isLt]
    exact decide_eq_true hj
  obtain ⟨i,hi,hjAt⟩ := List.mem_iff_getElem.mp hIn
  have hs : t-1 < t := by omega
  have hMul : (i+1)*t ≤ index.length*t := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hi)
  have hLoc : t-1+i*t < (i+1)*t := by rw [Nat.succ_mul]; omega
  let r : Fin (rounds jobs depth) := ⟨t-1+i*t,hLoc.trans_le hMul⟩
  have hDiv : r.val/t = i := by
    change (t-1+i*t)/t = i
    rw [Nat.add_mul_div_right _ _ ht,Nat.div_eq_of_lt hs,Nat.zero_add]
  have hMod : r.val%t = t-1 := by
    change (t-1+i*t)%t = t-1
    rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hs]
  refine ⟨r,Fin.ext ?_,?_⟩
  · change index.getD (r.val/t) 0 = j.val
    rw [hDiv,List.getD_eq_getElem _ _ hi,hjAt]
  · change r.val%t+1 = (fourTreeNodeOrder depth).length
    rw [hMod,fourTreeNodeOrder_length]
    exact Nat.sub_add_cancel ht

/-- Every non-CCZ root on the complete original Four roster has the
exact authenticated plaintext and original root pad on its first leaf.
For a depth-zero tree this is already the original MBQC leaf. -/
theorem original_root_column_of_job (raw : History v depth jobs) (j : Fin jobs.length) (hj : jobs[j] ≠ .ccz) :
    let h := jobs[j].realCopies_of_four depth hj
    let root : Fin (jobs[j].realCopies depth) := ⟨0,by rw [h]; positivity⟩
    ∃ c : ℂ, R.columnsThrough raw (rounds jobs depth) j root =
      c • (wordPadMatrix (distillationReplayKey (jobs[j].distillationOrientation v) (R.originalLeafPads j) 0 depth) *ᵥ
        jobs[j].plainResourceColumn v (R.originalJobSecret j) π) := by
  intro h root
  by_cases hd : depth = 0
  · subst depth
    refine ⟨1,?_⟩
    rw [one_smul,distillationReplayKey_leaf]
    rfl
  · obtain ⟨r,he,hLast⟩ := lastRound_exists j hj (Nat.pos_of_ne_zero hd)
    subst j
    exact R.original_root_column raw r hLast

/-- Every original CCZ preparation leaf bypasses the four-ary replay.
Its initial authenticated ciphertext and original pad are still present. -/
theorem columnsThrough_ccz (raw : History v depth jobs) (j : Fin jobs.length) (hj : jobs[j] = .ccz)
    (k : ℕ) (hBound : k ≤ rounds jobs depth) : R.columnsThrough raw k j = R.originalColumns j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let r : Fin (rounds jobs depth) := ⟨k,by omega⟩
    have hOther : j ≠ job r := fun h => kind_four r ((congrArg (fun i : Fin jobs.length => jobs[i]) h).symm.trans hj)
    rw [show R.columnsThrough raw (k+1) = _ from R.columnsThrough_succ raw r,
      R.advance_other r (raw (job r) (node r)) _ j hOther]
    exact ih (by omega)

/-- The literal physical projections produce exactly the authenticated
forest of each resource kind's native columns, with the original
preparation spectator amplitude retained. -/
theorem strict_physical_output (raw : R.StrictReportArray)
    (ref : ({i : Fin ambient // i ∉ Set.range R.originalWirePlacement} → Bool) → ℂ) :
    let ψ := fourForestState R.originalWirePlacement R.originalColumns ref
    ∃ hist : History v depth jobs,
      (List.ofFn fun i => R.physical i (raw.val i) (raw.property i)).foldl FourPhysicalRecord.project ψ =
        fourForestState R.originalWirePlacement (R.columnsThrough hist (rounds jobs depth)) ref := by
  intro ψ
  let layers := List.ofFn fun i => R.project i (raw.val i)
  have hPrefix (k : ℕ) (hk : k ≤ rounds jobs depth) : ∃ hist : History v depth jobs,
      (layers.take k).foldl (fun s f => f s) ψ =
        fourForestState R.originalWirePlacement (R.columnsThrough hist k) ref := by
    induction k with
    | zero => exact ⟨fun _ _ _ _ => 0,rfl⟩
    | succ k ih =>
      let i : Fin (rounds jobs depth) := ⟨k,by omega⟩
      obtain ⟨prior,hPrior⟩ := ih (by omega)
      obtain ⟨hist,hHist⟩ := R.columnsThrough_extend prior i (raw.val i)
      have hAt : k < layers.length := by simpa only [layers,List.length_ofFn] using i.isLt
      have hRow : layers[k] = R.project i (raw.val i) := by simp only [layers,List.getElem_ofFn]; rfl
      refine ⟨hist,?_⟩
      rw [List.take_succ_eq_append_getElem hAt,List.foldl_append,List.foldl_cons,List.foldl_nil,hPrior,hRow,R.project_forest]
      exact congrArg (fun c => fourForestState R.originalWirePlacement c ref) hHist
  obtain ⟨hist,h⟩ := hPrefix (rounds jobs depth) le_rfl
  have hLen : layers.length = rounds jobs depth := List.length_ofFn
  have hMap : layers = (List.ofFn fun i => R.physical i (raw.val i) (raw.property i)).map (fun a s => a.project s) := by
    rw [List.map_ofFn]
    rfl
  rw [List.take_of_length_le hLen.le,hMap,List.foldl_map] at h
  exact ⟨hist,h⟩

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
