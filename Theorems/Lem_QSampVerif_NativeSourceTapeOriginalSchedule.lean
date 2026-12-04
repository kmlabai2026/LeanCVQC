import Theorems.Lem_QSampVerif_NativeSourceTapeOrderedPlacement
import Theorems.Lem_QSampVerif_RSPFixedWindowTags

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity

/-- The live source chart grows precisely at the actual retained calls
in the original attempt order. Tests and surplus preparations use the
same current chart. -/
def nativeSourceAttemptRank (windows : RSPKeepWindows) (i : ℕ) : ℕ :=
  ((windows.tagged.take i).filter Prod.snd).length

theorem nativeSourceAttemptRank_zero (windows : RSPKeepWindows) : nativeSourceAttemptRank windows 0 = 0 := rfl

theorem nativeSourceAttemptRank_mono (windows : RSPKeepWindows) : Monotone (nativeSourceAttemptRank windows) := by
  intro i j hij
  unfold nativeSourceAttemptRank
  exact ((List.take_isPrefix_take.mpr (Or.inl hij)).filter Prod.snd).length_le

theorem nativeSourceAttemptRank_succ (windows : RSPKeepWindows) (i : Fin windows.tagged.length) :
    nativeSourceAttemptRank windows (i.val+1) = nativeSourceAttemptRank windows i.val + (windows.tagged.get i).2.toNat := by
  rw [nativeSourceAttemptRank,List.take_succ_eq_append_getElem i.isLt,List.filter_append,List.length_append]
  change _ + ([windows.tagged.get i].filter Prod.snd).length = _
  cases h : (windows.tagged.get i).2 <;> simp [nativeSourceAttemptRank,List.get_eq_getElem] at h ⊢ <;> simp [h]

theorem nativeSourceAttemptRank_le (windows : RSPKeepWindows) (i : ℕ) :
    nativeSourceAttemptRank windows i ≤ windows.before.length := by
  have hLength : (windows.tagged.filter Prod.snd).length = windows.before.length := by
    have h := congrArg List.length windows.tagged_retained
    simpa only [List.length_map] using h
  rw [← hLength]
  exact ((List.take_sublist i windows.tagged).filter Prod.snd).length_le

theorem nativeSourceAttemptRank_final (windows : RSPKeepWindows) :
    nativeSourceAttemptRank windows windows.tagged.length = windows.before.length := by
  unfold nativeSourceAttemptRank
  rw [List.take_length]
  have h := congrArg List.length windows.tagged_retained
  simpa only [List.length_map] using h

theorem nativeSourceAttemptRank_literal_succ (choose : ℕ → Bool) (K N : ℕ)
    (i : Fin N) :
    let windows := rspSourceKeepWindows choose K N
    nativeSourceAttemptRank windows (i.val+1) = nativeSourceAttemptRank windows i.val +
      (decide (i.val ∈ rspKeptIndices choose K N)).toNat := by
  intro windows
  have hTags := rspSourceKeepWindows_tagged choose K N
  have hLength : windows.tagged.length = N := by simp only [windows,hTags,List.length_map,List.length_range]
  let j : Fin windows.tagged.length := Fin.cast hLength.symm i
  have hRank := nativeSourceAttemptRank_succ windows j
  have hRead : (windows.tagged.get j).2 = decide (i.val ∈ rspKeptIndices choose K N) := by
    change (windows.tagged[j.val]'j.isLt).2 = _
    simp only [windows,hTags,List.getElem_map,List.getElem_range,j,Fin.val_cast]
  rw [hRead] at hRank
  exact hRank

/-- The actual live register at any original attempt occupies its
chronological coordinates in the final retained chart. -/
def nativeSourceAttemptChart (n : ℕ) (windows : RSPKeepWindows) (i : ℕ) :
    Fin (nativeSourceWidth n (nativeSourceAttemptRank windows i)) ↪ Fin (nativeSourceWidth n windows.before.length) :=
  let k := nativeSourceAttemptRank windows i
  let extra := windows.before.length-k
  (nativeSourceFuturePlacement n k extra).trans (finCongr
    (congrArg (nativeSourceWidth n) (Nat.add_sub_of_le (nativeSourceAttemptRank_le windows i)))).toEmbedding

private theorem nativeSourceFuturePlacement_val (n k extra : ℕ) (j : Fin (nativeSourceWidth n k)) :
    (nativeSourceFuturePlacement n k extra j).val = j.val+extra*(headTagTail 9+2) := by
  induction extra with
  | zero => simp [nativeSourceFuturePlacement]
  | succ extra ih =>
    change (headTagTail 9+2)+(nativeSourceFuturePlacement n k extra j).val = j.val+(extra+1)*(headTagTail 9+2)
    rw [ih,Nat.add_mul,one_mul]
    omega

theorem nativeSourceAttemptChart_val (n : ℕ) (windows : RSPKeepWindows) (i : ℕ)
    (j : Fin (nativeSourceWidth n (nativeSourceAttemptRank windows i))) :
    (nativeSourceAttemptChart n windows i j).val = j.val+(windows.before.length-nativeSourceAttemptRank windows i)*(headTagTail 9+2) :=
  nativeSourceFuturePlacement_val n _ _ j

/-- Relative placement from any earlier original attempt to the
selected cutoff. The exact later retained count determines its shift. -/
def nativeSourceAttemptChartTo (n : ℕ) (windows : RSPKeepWindows) (i j : ℕ) (h : i ≤ j) :
    Fin (nativeSourceWidth n (nativeSourceAttemptRank windows i)) ↪
      Fin (nativeSourceWidth n (nativeSourceAttemptRank windows j)) :=
  let a := nativeSourceAttemptRank windows i
  let b := nativeSourceAttemptRank windows j
  (nativeSourceFuturePlacement n a (b-a)).trans (finCongr
    (congrArg (nativeSourceWidth n) (Nat.add_sub_of_le (nativeSourceAttemptRank_mono windows h)))).toEmbedding

theorem nativeSourceAttemptChartTo_val (n : ℕ) (windows : RSPKeepWindows) (i j : ℕ) (h : i ≤ j)
    (q : Fin (nativeSourceWidth n (nativeSourceAttemptRank windows i))) :
    (nativeSourceAttemptChartTo n windows i j h q).val =
      q.val+(nativeSourceAttemptRank windows j-nativeSourceAttemptRank windows i)*(headTagTail 9+2) :=
  nativeSourceFuturePlacement_val n _ _ q

theorem nativeSourceAttemptChartTo_trans_final (n : ℕ) (windows : RSPKeepWindows) (i j : ℕ) (h : i ≤ j) :
    (nativeSourceAttemptChartTo n windows i j h).trans (nativeSourceAttemptChart n windows j) = nativeSourceAttemptChart n windows i := by
  apply Function.Embedding.ext
  intro q
  apply Fin.ext
  change (nativeSourceAttemptChart n windows j (nativeSourceAttemptChartTo n windows i j h q)).val = _
  rw [nativeSourceAttemptChart_val,nativeSourceAttemptChartTo_val,nativeSourceAttemptChart_val]
  let a := nativeSourceAttemptRank windows i
  let b := nativeSourceAttemptRank windows j
  let c := windows.before.length
  let d := headTagTail 9+2
  change (q.val+(b-a)*d)+(c-b)*d = q.val+(c-a)*d
  have hab : a ≤ b := nativeSourceAttemptRank_mono windows h
  have hbc : b ≤ c := nativeSourceAttemptRank_le windows j
  have h := show (b-a)+(c-b) = c-a by omega
  rw [Nat.add_assoc,← Nat.add_mul,h]

theorem nativeSourceAttemptChart_stationary (n : ℕ) (windows : RSPKeepWindows) (i : Fin windows.tagged.length)
    (h : (windows.tagged.get i).2 = false) :
    let hRank : nativeSourceAttemptRank windows i.val = nativeSourceAttemptRank windows (i.val+1) := by
      rw [nativeSourceAttemptRank_succ,h]
      rfl
    ((finCongr (congrArg (nativeSourceWidth n) hRank)).toEmbedding.trans (nativeSourceAttemptChart n windows (i.val+1))) =
      nativeSourceAttemptChart n windows i.val := by
  intro hRank
  ext j
  rw [Function.Embedding.trans_apply,nativeSourceAttemptChart_val,nativeSourceAttemptChart_val]
  change j.val+_ = j.val+_
  exact congrArg (fun k => j.val+(windows.before.length-k)*(headTagTail 9+2)) hRank.symm

theorem nativeSourceAttemptChart_growing (n : ℕ) (windows : RSPKeepWindows) (i : Fin windows.tagged.length)
    (h : (windows.tagged.get i).2 = true) :
    let hRank : nativeSourceAttemptRank windows i.val+1 = nativeSourceAttemptRank windows (i.val+1) := by
      rw [nativeSourceAttemptRank_succ,h]
      rfl
    let k := nativeSourceAttemptRank windows i.val
    (((regularTagInputWire (nativeSourceWidth n k)).trans (finCongr (congrArg (nativeSourceWidth n) hRank)).toEmbedding).trans
      (nativeSourceAttemptChart n windows (i.val+1))) = nativeSourceAttemptChart n windows i.val := by
  intro hRank k
  ext j
  let j' := (finCongr (congrArg (nativeSourceWidth n) hRank)) (regularTagInputWire (nativeSourceWidth n k) j)
  change (nativeSourceAttemptChart n windows (i.val+1) j').val = (nativeSourceAttemptChart n windows i.val j).val
  rw [nativeSourceAttemptChart_val n windows (i.val+1) j',nativeSourceAttemptChart_val n windows i.val j]
  change ((headTagTail 9+2)+j.val)+(windows.before.length-nativeSourceAttemptRank windows (i.val+1))*(headTagTail 9+2) =
    j.val+(windows.before.length-nativeSourceAttemptRank windows i.val)*(headTagTail 9+2)
  have hCount := nativeSourceAttemptRank_le windows (i.val+1)
  have hExtra : windows.before.length-nativeSourceAttemptRank windows i.val =
      (windows.before.length-nativeSourceAttemptRank windows (i.val+1))+1 := by omega
  rw [hExtra,Nat.add_mul,one_mul]
  omega

/-- The selected retained cutoff uses the actual grown chart.
Every earlier native stage goes to its same final coordinates after
placing the original prefix in this cutoff chart. -/
theorem nativeSourceAttemptCut_prefix_chart (n : ℕ) (windows : RSPKeepWindows) (i : Fin windows.tagged.length)
    (h : (windows.tagged.get i).2 = true) (j : ℕ) (hj : j ≤ i.val) :
    let rank := nativeSourceAttemptRank windows
    let hRank : rank i.val+1 = rank (i.val+1) := by
      change nativeSourceAttemptRank windows i.val+1 = nativeSourceAttemptRank windows (i.val+1)
      rw [nativeSourceAttemptRank_succ,h]
      rfl
    let chart := (finCongr (congrArg (nativeSourceWidth n) hRank)).toEmbedding.trans
      (nativeSourceAttemptChart n windows (i.val+1))
    (nativeSourceAttemptChartTo n windows j i.val hj).trans
        ((regularTagInputWire (nativeSourceWidth n (rank i.val))).trans chart) =
      nativeSourceAttemptChart n windows j := by
  intro rank hRank chart
  have hCut : (regularTagInputWire (nativeSourceWidth n (rank i.val))).trans chart = nativeSourceAttemptChart n windows i.val := by
    exact nativeSourceAttemptChart_growing n windows i h
  rw [hCut,nativeSourceAttemptChartTo_trans_final]

/-- Read the physical attempt index and retained rank from its place
in the original tagged list. -/
theorem nativeSourceAttemptRank_ofSplit (choose : ℕ → Bool) (K N i : ℕ) (kept : Bool)
    (prior rest : List (ℕ × Bool))
    (hSplit : (rspSourceKeepWindows choose K N).tagged = prior ++ (i,kept)::rest) :
    let windows := rspSourceKeepWindows choose K N
    nativeSourceAttemptRank windows i = (prior.filter Prod.snd).length ∧ i < N ∧ windows.tagged[i]? = some (i,kept) := by
  intro windows
  change windows.tagged = prior ++ (i,kept)::rest at hSplit
  have hLength : windows.tagged.length = N := by simp [windows,rspSourceKeepWindows_tagged]
  have hFit : prior.length < N := by
    have h := congrArg List.length hSplit
    simp only [List.length_append,List.length_cons,hLength] at h
    omega
  have hHere : windows.tagged[prior.length]? = some (i,kept) := by
    rw [hSplit,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  have hAt : i = prior.length := by
    have hIndex := congrArg (fun (l : List ℕ) => l[prior.length]?)
      ((windows.tagged_indices).trans (rspSourceKeepWindows_spec choose K N).2)
    change (windows.tagged.map Prod.fst)[prior.length]? = (List.range N)[prior.length]? at hIndex
    rw [List.getElem?_map,hHere,Option.map_some,List.getElem?_eq_getElem (by simpa using hFit),List.getElem_range] at hIndex
    exact Option.some.inj hIndex
  refine ⟨?_,hAt ▸ hFit,hAt ▸ hHere⟩
  unfold nativeSourceAttemptRank
  rw [hAt,hSplit,List.take_append_length]

/-- The ordered execution reaches the original kept attempt at its
window rank, after every intervening unretained reply in that window. -/
theorem nativeSourceAttemptRank_atRetained (choose : ℕ → Bool) (K N : ℕ)
    (k : Fin (rspSourceKeepWindows choose K N).before.length) :
    let windows := rspSourceKeepWindows choose K N
    let row := windows.before.get k
    nativeSourceAttemptRank windows row.2 = k.val ∧
      row.2 < N ∧ windows.tagged[row.2]? = some (row.2,true) := by
  intro windows row
  let emit (w : List ℕ × ℕ) := w.1.map (fun i => (i,false)) ++ [(w.2,true)]
  let prior := (windows.before.take k.val).flatMap emit ++ row.1.map (fun i => (i,false))
  let rest := (windows.before.drop (k.val+1)).flatMap emit ++ windows.after.map (fun i => (i,false))
  have hRows : windows.before = windows.before.take k.val ++ row :: windows.before.drop (k.val+1) := by
    exact (List.take_append_drop k.val windows.before).symm.trans
      (congrArg ((windows.before.take k.val) ++ ·) (List.drop_eq_getElem_cons k.isLt))
  have hSplit : windows.tagged = prior ++ (row.2,true)::rest := by
    have h := congrArg (fun rows => rows.flatMap emit ++ windows.after.map (fun i => (i,false))) hRows
    simpa only [RSPKeepWindows.tagged,emit,prior,rest,List.flatMap_append,List.flatMap_cons,List.append_assoc,
      List.singleton_append,List.cons_append,List.nil_append] using h
  obtain ⟨hRank,hFit,hHere⟩ := nativeSourceAttemptRank_ofSplit choose K N row.2 true prior rest hSplit
  refine ⟨hRank.trans ?_,hFit,hHere⟩
  have hRowFilter (w : List ℕ × ℕ) : (emit w).filter Prod.snd = [(w.2,true)] := by
    simp [emit,List.filter_map,Function.comp_def]
  simp only [prior,List.filter_append,List.filter_flatMap,hRowFilter,List.filter_map,Function.comp_def]
  have hLe : k.val ≤ windows.before.length := k.isLt.le
  simp only [List.length_append,List.length_flatMap,List.length_singleton,List.map_const',List.sum_replicate,
    List.length_take,Nat.min_eq_left hLe,List.filter_false,List.map_nil,List.length_nil,Nat.add_zero,nsmul_eq_mul,Nat.mul_one]
  rfl

end QSampVerif.HNTest.NativeLabel
