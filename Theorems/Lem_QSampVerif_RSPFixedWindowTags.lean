import Theorems.Lem_QSampVerif_RSPFixedKeepWindows

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace QSampVerif.HNTest

/-- Mark each original attempt by whether it consumes a retained slot.
Every intervening test and surplus attempt keeps its chronological place. -/
def RSPKeepWindows.tagged (windows : RSPKeepWindows) : List (ℕ × Bool) :=
  windows.before.flatMap (fun w => w.1.map (fun i => (i,false)) ++ [(w.2,true)]) ++
    windows.after.map (fun i => (i,false))

theorem RSPKeepWindows.tagged_indices (w : RSPKeepWindows) : w.tagged.map Prod.fst = w.flatten := by
  cases w with
  | mk before after =>
    unfold RSPKeepWindows.tagged RSPKeepWindows.flatten
    simp only [List.map_append,List.map_map]
    induction before with
    | nil => simp [Function.comp_def]
    | cons row rest ih =>
      simpa [List.flatMap_cons,List.map_map,Function.comp_def,List.append_assoc] using
        congrArg (fun l => row.1 ++ [row.2] ++ l) ih

theorem RSPKeepWindows.tagged_retained (w : RSPKeepWindows) :
    (w.tagged.filter Prod.snd).map Prod.fst = w.before.map Prod.snd := by
  cases w with
  | mk before after =>
    unfold RSPKeepWindows.tagged
    have hAfter : (after.map (fun i => (i,false))).filter Prod.snd = [] := by simp [List.filter_map,Function.comp_def]
    rw [List.filter_append,hAfter,List.append_nil]
    induction before with
    | nil => rfl
    | cons row rest ih =>
      simpa [List.flatMap_cons,List.filter_append,List.filter_map,Function.comp_def] using
        congrArg (fun l => row.2 :: l) ih

/-- The tagged window replay is precisely the original chronological
range, with a retained flag only at the true selected positions. -/
theorem rspSourceKeepWindows_tagged (choose : ℕ → Bool) (K attempts : ℕ) :
    (rspSourceKeepWindows choose K attempts).tagged =
      (List.range attempts).map (fun i => (i,decide (i ∈ rspKeptIndices choose K attempts))) := by
  let w := rspSourceKeepWindows choose K attempts
  let kept := rspKeptIndices choose K attempts
  have hSpec := rspSourceKeepWindows_spec choose K attempts
  have hIndex : w.tagged.map Prod.fst = List.range attempts := w.tagged_indices.trans hSpec.2
  have hKept : (w.tagged.filter Prod.snd).map Prod.fst = kept := w.tagged_retained.trans hSpec.1
  have hNodup : (w.tagged.map Prod.fst).Nodup := hIndex ▸ List.nodup_range
  have hFlag (p : ℕ × Bool) (hp : p ∈ w.tagged) : p.2 = decide (p.1 ∈ kept) := by
    rw [← hKept]
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      exact decide_eq_true (List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,h⟩,rfl⟩)
    · intro h
      obtain ⟨q,hq,hQ⟩ := List.mem_map.mp (of_decide_eq_true h)
      have hq' := List.mem_filter.mp hq
      have eq := List.inj_on_of_nodup_map hNodup hq'.1 hp hQ
      simpa only [eq] using hq'.2
  change w.tagged = (List.range attempts).map (fun i => (i,decide (i ∈ kept)))
  rw [← hIndex,List.map_map]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    let p := w.tagged[i]
    have hp : p ∈ w.tagged := List.getElem_mem hi
    rw [List.getElem_map]
    change p = (p.1,decide (p.1 ∈ kept))
    exact Prod.ext rfl (hFlag p hp)

end QSampVerif.HNTest
