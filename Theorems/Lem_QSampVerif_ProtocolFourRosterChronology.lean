import Theorems.Lem_QSampVerif_ProtocolFourRosterForest
import Theorems.Lem_QSampVerif_NativeChronologicalMass

set_option autoImplicit false
set_option maxRecDepth 8300
set_option maxHeartbeats 5000000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open Distillation TrapCode NativeFixedTranscript
open scoped Classical

noncomputable section

variable {v depth bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)

private abbrev Reports (n : ℕ) := Fin 3 → Fin n → ZMod 2
private abbrev History (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, FourTreeNode depth → Reports (jobs[j].resourceRows v)

private theorem div_pos_for_round (r : Fin (rounds jobs depth)) : 0 < distillationRounds depth := by
  by_contra! h
  have hz : rounds jobs depth = 0 := by
    unfold rounds
    rw [show distillationRounds depth = 0 from Nat.eq_zero_of_le_zero h,Nat.mul_zero]
  exact Nat.not_lt_zero _ (r.isLt.trans_eq hz)

private theorem selectedJob_div {s r : Fin (rounds jobs depth)} :
    job s = job r ↔ s.val/distillationRounds depth = r.val/distillationRounds depth := by
  let t := distillationRounds depth
  have ht : 0 < t := div_pos_for_round r
  let list := fourPreparationJobIndices jobs
  have hIn (i : Fin (rounds jobs depth)) : i.val/t < list.length := (Nat.div_lt_iff_lt_mul ht).2 i.isLt
  have hAt (i : Fin (rounds jobs depth)) : (job i).val = list[i.val/t]'(hIn i) := by
    change list.getD (i.val/t) 0 = _
    exact List.getD_eq_getElem _ _ (hIn i)
  have hInjective : Function.Injective (fun i : Fin list.length => list[i]) :=
    List.nodup_iff_injective_getElem.1 ((List.nodup_range).filter _)
  constructor
  · intro h
    have he : (⟨s.val/t,hIn s⟩ : Fin list.length) = ⟨r.val/t,hIn r⟩ :=
      hInjective ((hAt s).symm.trans ((congrArg Fin.val h).trans (hAt r)))
    exact congrArg Fin.val he
  · intro h
    have he : (⟨s.val/t,hIn s⟩ : Fin list.length) = ⟨r.val/t,hIn r⟩ := Fin.ext h
    exact Fin.ext ((hAt s).trans ((congrArg (fun i : Fin list.length => list[i]) he).trans (hAt r).symm))

private abbrev firstRound (r : Fin (rounds jobs depth)) : ℕ := (r.val / distillationRounds depth)*distillationRounds depth

private theorem nodeMod (r : Fin (rounds jobs depth)) : (nodeIndex r).val = r.val-firstRound r := by
  change r.val % distillationRounds depth = _
  have hm := Nat.mod_add_div r.val (distillationRounds depth)
  rw [Nat.mul_comm (distillationRounds depth)] at hm
  change r.val % distillationRounds depth = r.val - ((r.val/distillationRounds depth)*distillationRounds depth)
  omega

private theorem scheduledEarlier {s r : Fin (rounds jobs depth)} (h : s.val ≤ r.val) :
    job s = job r ↔ firstRound r ≤ s.val := by
  let t := distillationRounds depth
  have ht : 0 < t := div_pos_for_round r
  rw [selectedJob_div]
  constructor
  · intro he
    have hs := Nat.mod_add_div s.val t
    change s.val/t = r.val/t at he
    rw [he,Nat.mul_comm t] at hs
    exact Nat.le_of_add_left_le (le_of_eq hs)
  · intro hFirst
    exact le_antisymm (Nat.div_le_div_right h) ((Nat.le_div_iff_mul_le ht).2 hFirst)

theorem nodeOrder_split (r : Fin (rounds jobs depth)) :
    fourTreeNodeOrder depth = (fourTreeNodeOrder depth).take (nodeIndex r).val ++
      node r::(fourTreeNodeOrder depth).drop ((nodeIndex r).val+1) := by
  calc
    _ = (fourTreeNodeOrder depth).take ((nodeIndex r).val+1) ++
        (fourTreeNodeOrder depth).drop ((nodeIndex r).val+1) := (List.take_append_drop ..).symm
    _ = _ := by rw [List.take_succ_eq_append_getElem (nodeIndex r).isLt,List.append_assoc]; rfl

/-- Replay the original physical columns in the canonical global round
order, using the raw history divided into its original job and node. -/
def columnsThrough (raw : History v depth jobs) (k : ℕ) :=
  ((List.ofFn (id : Fin (rounds jobs depth) → Fin (rounds jobs depth))).take k).foldl
    (fun columns i => R.advance i (raw (job i) (node i)) columns) R.originalColumns

private theorem columnsThrough_succ (raw : History v depth jobs) (i : Fin (rounds jobs depth)) :
    R.columnsThrough raw (i.val+1) = R.advance i (raw (job i) (node i)) (R.columnsThrough raw i.val) := by
  have hi : i.val < (List.ofFn (id : Fin (rounds jobs depth) → Fin (rounds jobs depth))).length := by
    rw [List.length_ofFn]
    exact i.isLt
  unfold columnsThrough
  rw [List.take_succ_eq_append_getElem hi,List.foldl_append,List.foldl_cons,List.foldl_nil,List.getElem_ofFn]
  rfl

private theorem advance_self (raw : History v depth jobs) (k : ℕ) (r : Fin (rounds jobs depth))
    (j : Fin jobs.length) (hj : job r = j) (h : jobs[j].realCopies depth = 4^depth) (l : Fin (4^depth)) :
    R.advance r (raw (job r) (node r)) (R.columnsThrough raw k) j (Fin.cast h.symm l) =
      (node r).updateColumns (jobs[j].distillationOrientation v)
        (preparationDistillationDecodedChecks jobs[j] (R.originalJobSecret j) (PreparationTreeKind.reportPerm v π))
        ((node r).replayedKeys (jobs[j].distillationOrientation v) (R.originalLeafPads j))
        (raw j (node r)) (fun a => R.columnsThrough raw k j (Fin.cast h.symm a)) l := by
  subst j
  unfold advance
  rw [Function.update_self]
  have he : Fin.cast (jobs[job r].realCopies_of_four depth (kind_four r)) (Fin.cast h.symm l) = l := Fin.ext rfl
  rw [he]
  rfl

/-- At each original roster turn, the addressed job's columns are exactly
those obtained by replaying its earlier bottom-up nodes. Earlier jobs
remain part of the forest reference and cannot enter the local replay. -/
theorem columnsThrough_job (raw : History v depth jobs) (r : Fin (rounds jobs depth)) (k : ℕ) (hk : k ≤ r.val) :
    let j := job r
    let h := jobs[j].realCopies_of_four depth (kind_four r)
    ∀ l : Fin (4^depth), R.columnsThrough raw k j (Fin.cast h.symm l) =
      fourTreeColumns (jobs[j].distillationOrientation v) (R.decodedCheck r) (R.originalLeafPads j) (raw j)
        ((fourTreeNodeOrder depth).take (k-firstRound r)) (fun a => R.originalColumns j (Fin.cast h.symm a)) l := by
  intro j h
  let t := distillationRounds depth
  let before := firstRound r
  let order := fourTreeNodeOrder depth
  let p := jobs[j].distillationOrientation v
  let c := R.decodedCheck r
  let pads := R.originalLeafPads j
  let initial := fun (a : Fin (4^depth)) => R.originalColumns j (Fin.cast h.symm a)
  induction k with
  | zero => intro l; simp only [Nat.zero_sub,columnsThrough,List.take_zero,List.foldl_nil,fourTreeColumns]
  | succ k ih =>
    intro l
    change R.columnsThrough raw (k+1) j (Fin.cast h.symm l) =
      fourTreeColumns p c pads (raw j) (order.take (k+1-before)) initial l
    let s : Fin (rounds jobs depth) := ⟨k,by exact (Nat.lt_of_succ_le hk).trans r.isLt⟩
    have ih' (a : Fin (4^depth)) : R.columnsThrough raw k j (Fin.cast h.symm a) =
        fourTreeColumns p c pads (raw j) (order.take (k-before)) initial a := ih (by omega) a
    rw [show R.columnsThrough raw (k+1) = _ from R.columnsThrough_succ raw s]
    by_cases hEarlier : k < before
    · have hn : j ≠ job s := fun eq => (Nat.not_le_of_lt hEarlier) ((scheduledEarlier (by show k ≤ r.val; omega)).1 eq.symm)
      rw [R.advance_other s _ _ j hn,ih',show k+1-before = k-before by omega]
    · have hs : job s = j := (scheduledEarlier (by show k ≤ r.val; omega)).2 (Nat.le_of_not_gt hEarlier)
      have hDiv : s.val/t = r.val/t := selectedJob_div.1 hs
      have hMod : (nodeIndex s).val = k-before := by
        have he := nodeMod s
        change (nodeIndex s).val = k-(s.val/t)*t at he
        rw [hDiv] at he
        exact he
      have hTake : order.take (k+1-before) = order.take (k-before) ++ [node s] := by
        have ho : k-before < order.length := hMod ▸ (nodeIndex s).isLt
        rw [show k+1-before = (k-before)+1 by omega,List.take_succ_eq_append_getElem ho]
        congr 2
        have he : (⟨k-before,ho⟩ : Fin order.length) = nodeIndex s := Fin.ext (by exact hMod.symm)
        exact congrArg (fun i : Fin order.length => order[i]) he
      rw [R.advance_self raw k s j hs h l,hTake,fourTreeColumns_append]
      change (node s).updateColumns p c ((node s).replayedKeys p pads) (raw j (node s))
        (fun a => R.columnsThrough raw k j (Fin.cast h.symm a)) l =
          (node s).updateColumns p c ((node s).replayedKeys p pads) (raw j (node s))
            (fourTreeColumns p c pads (raw j) (order.take (k-before)) initial) l
      rw [show (fun a => R.columnsThrough raw k j (Fin.cast h.symm a)) = _ from funext ih']

/-- The chronological strict report sum preserves honest mass at each
literal original roster round, even after arbitrary earlier reports. -/
theorem chronological_nodeMass (raw : History v depth jobs) (r : Fin (rounds jobs depth))
    (ref : ({i : Fin ambient // i ∉ Set.range R.originalWirePlacement} → Bool) → ℂ) :
    let ψ := fourForestState R.originalWirePlacement (R.columnsThrough raw r.val) ref
    (∑ a : Qubits (3*jobs[job r].resourceRows v), bornWeight (R.project r ((distillationRawEquiv _).symm a) ψ)) =
      bornWeight ψ := by
  intro ψ
  apply R.original_nodeMass r (R.columnsThrough raw r.val) ref (raw (job r)) (nodeOrder_split r)
  have h := R.columnsThrough_job raw r r.val le_rfl
  rw [← nodeMod r] at h
  exact h

private theorem round_eq_of_job_node {s r : Fin (rounds jobs depth)}
    (hj : job s = job r) (hn : node s = node r) : s = r := by
  have hDiv := selectedJob_div.1 hj
  have hNoDup : (fourTreeNodeOrder depth).Nodup := fourTreeNodeOrder_pairwise.imp (fun h => h.1)
  have he : nodeIndex s = nodeIndex r := List.nodup_iff_injective_getElem.1 hNoDup hn
  have hMod : s.val % distillationRounds depth = r.val % distillationRounds depth := congrArg Fin.val he
  have hs := Nat.mod_add_div s.val (distillationRounds depth)
  rw [hDiv,hMod] at hs
  exact Fin.ext (hs.symm.trans (Nat.mod_add_div r.val (distillationRounds depth)))

private theorem columnsThrough_congr (left right : History v depth jobs) (k : ℕ)
    (hk : k ≤ rounds jobs depth) (hAt : ∀ r : Fin (rounds jobs depth), r.val < k →
      left (job r) (node r) = right (job r) (node r)) :
    R.columnsThrough left k = R.columnsThrough right k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let i : Fin (rounds jobs depth) := ⟨k,by omega⟩
    rw [show R.columnsThrough left (k+1) = _ from R.columnsThrough_succ left i,
      show R.columnsThrough right (k+1) = _ from R.columnsThrough_succ right i,
      ih (by omega) (fun r hr => hAt r (by omega)),hAt i (by exact Nat.lt_succ_self k)]

private theorem columnsThrough_extend (raw : History v depth jobs) (i : Fin (rounds jobs depth))
    (a : Reports (jobs[job i].resourceRows v)) :
    ∃ later : History v depth jobs, R.advance i a (R.columnsThrough raw i.val) = R.columnsThrough later (i.val+1) := by
  let later : History v depth jobs :=
    Function.update raw (job i) (Function.update (raw (job i)) (node i) a)
  have hNew : later (job i) (node i) = a := by simp only [later,Function.update_self]
  have hOld : R.columnsThrough raw i.val = R.columnsThrough later i.val := by
    apply R.columnsThrough_congr _ _ _ i.isLt.le
    intro r hr
    by_cases hj : job r = job i
    · have hn : node r ≠ node i := fun he => (Nat.ne_of_lt hr) (congrArg Fin.val (round_eq_of_job_node hj he))
      have hRow {j : Fin jobs.length} (h : j = job i) (n : FourTreeNode depth) (hne : n ≠ node i) :
          later j n = raw j n := by
        subst j
        simp only [later,Function.update_self,Function.update_of_ne hne]
      exact (hRow hj (node r) hn).symm
    · rw [show later (job r) = _ from Function.update_of_ne hj ..]
  exact ⟨later,((congrArg (R.advance i a) hOld).trans (by rw [R.columnsThrough_succ,hNew]))⟩

/-- The complete original Four roster preserves all honest authenticated
mass when summed over its dependent chronological raw report space. -/
theorem chronological_mass (ref : ({i : Fin ambient // i ∉ Set.range R.originalWirePlacement} → Bool) → ℂ) :
    let N := rounds jobs depth
    let ψ := fourForestState R.originalWirePlacement R.originalColumns ref
    (∑ raw : ∀ i : Fin N, Reports (jobs[job i].resourceRows v),
      bornWeight ((List.ofFn fun i => R.project i (raw i)).foldl (fun s f => f s) ψ)) = bornWeight ψ := by
  intro N ψ
  let I (k : Fin (N+1)) (state : QState ambient) := ∃ raw : History v depth jobs,
    state = fourForestState R.originalWirePlacement (R.columnsThrough raw k.val) ref
  have hI : I 0 ψ := ⟨fun _ _ _ _ => 0,rfl⟩
  apply chronologicalFold_mass bornWeight N (fun i => Reports (jobs[job i].resourceRows v)) R.project I ψ hI
  intro i ρ hρ
  obtain ⟨hist,rfl⟩ := hρ
  constructor
  · let f (a : Reports (jobs[job i].resourceRows v)) :=
      bornWeight (R.project i a (fourForestState R.originalWirePlacement (R.columnsThrough hist i.val) ref))
    change (∑ a, f a) = bornWeight (fourForestState R.originalWirePlacement (R.columnsThrough hist i.val) ref)
    exact (Equiv.sum_comp (distillationRawEquiv _).symm f).symm.trans (R.chronological_nodeMass hist i ref)
  · intro a
    obtain ⟨later,hLater⟩ := R.columnsThrough_extend hist i a
    exact ⟨later,(R.project_forest i a (R.columnsThrough hist i.val) ref).trans
      (congrArg (fun cols => fourForestState R.originalWirePlacement cols ref) hLater)⟩

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
