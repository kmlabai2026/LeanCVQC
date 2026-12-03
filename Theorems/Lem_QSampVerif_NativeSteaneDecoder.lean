import Theorems.Lem_QSampVerif_NativeSteaneSyndromeGrid

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif.Steane

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic
open scoped Matrix

private theorem reportSlice_child (raw : Str) (start width : ℕ) (i : Fin 7) :
    block (reportSlice raw start (7*width)) i = reportSlice raw (start+i.val*width) width := by
  funext j
  change reportSlice raw start (7*width) (finProdFinEquiv (i,j)) = _
  have hVal : (finProdFinEquiv (i,j)).val = j.val+width*i.val := rfl
  simp only [reportSlice,hVal,Nat.mul_comm width i.val]
  congr 2
  omega

private theorem syndromeNodeWord_blockParity (raw : Str) (start width : ℕ) :
    blockParity (reportSlice raw start (7*width)) = syndromeNodeWord raw start width := by
  funext i
  change (∑ j, block (reportSlice raw start (7*width)) i j) = _
  rw [reportSlice_child]
  rfl

private theorem reportSlice_binDual_cast {n m : ℕ} (e : n = m) (C : Submodule (ZMod 2) (Fin n → ZMod 2))
    (raw : Str) (start : ℕ) :
    reportSlice raw start m ∈ binDual (e ▸ C) ↔ reportSlice raw start n ∈ binDual C := by
  subst m
  rfl

/-- The recursive code test is the root test and the seven smaller tests
on the original contiguous report intervals. -/
theorem reportSlice_checks_succ_iff (raw : Str) (start v : ℕ) :
    reportSlice raw start (7^(v+1)) ∈ binDual (checks (v+1)) ↔
      (∀ i : Fin 7, reportSlice raw (start+i.val*7^v) (7^v) ∈ binDual (checks v)) ∧
      syndromeNodeWord raw start (7^v) ∈ binDual checkSpace := by
  rw [checks,reportSlice_binDual_cast,mem_binDual_checks_next_iff,syndromeNodeWord_blockParity]
  simp only [reportSlice_child]

/-- The conditions retained from the public padded syndrome grid. -/
def syndromeGridPass (raw : Str) (start n : ℕ) : Prop :=
  ∀ width i : ℕ, 0 < width → syndromeGridActive n width i →
    syndromeNodeWord raw (start+7*width*i) width ∈ binDual checkSpace

private theorem gridWidth_dvd_pow (v width : ℕ) (hWidth : 7^Nat.clog 7 width = width)
    (hlt : width < 7^v) : 7*width ∣ 7^v := by
  have hlt' : 7^Nat.clog 7 width < 7^v := hWidth.trans_lt hlt
  have he : Nat.clog 7 width < v := (Nat.pow_lt_pow_iff_right (by decide : 1 < 7)).mp hlt'
  have hPower : 7*width = 7^(Nat.clog 7 width+1) := by rw [pow_succ',hWidth]
  rw [hPower]
  exact Nat.pow_dvd_pow 7 he

private theorem gridActive_position_lt (n width i : ℕ) (hWidth : 0 < width) (h : syndromeGridActive n width i) :
    width ≤ n ∧ i < n := by
  have hChild : width ≤ 7*width := by omega
  have hWidth' : 7*width ≤ 7*width*(i+1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (7*width) (Nat.one_le_iff_ne_zero.mpr (Nat.succ_ne_zero i))
  have hIndex : i+1 ≤ 7*width*(i+1) := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (i+1) (show 1 ≤ 7*width by omega)
  exact ⟨hChild.trans (hWidth'.trans h.2),lt_of_lt_of_le (Nat.lt_succ_self i) (hIndex.trans h.2)⟩

private theorem syndromeGridPass_succ (raw : Str) (start v : ℕ) :
    syndromeGridPass raw start (7^(v+1)) ↔
      (∀ i : Fin 7, syndromeGridPass raw (start+i.val*7^v) (7^v)) ∧
      syndromeNodeWord raw start (7^v) ∈ binDual checkSpace := by
  rw [pow_succ']
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro i width g hw hActive
      let a := 7*width
      let b := 7^v
      have ha : 0 < a := by dsimp only [a]; omega
      have hab : a ≤ b := (by simpa only [a,Nat.mul_one] using Nat.mul_le_mul_left a (show 1 ≤ g+1 by omega) :
        a ≤ a*(g+1)).trans hActive.2
      have hwb : width < b := by dsimp only [a] at hab; omega
      obtain ⟨m,hm⟩ := gridWidth_dvd_pow v width hActive.1 hwb
      change b = a*m at hm
      have hSize : g+1 ≤ m := by
        apply Nat.le_of_mul_le_mul_left _ ha
        rw [← hm]
        exact hActive.2
      have hLocal : i.val*m+g+1 ≤ 7*m := by
        calc
          i.val*m+g+1 = i.val*m+(g+1) := by omega
          _ ≤ i.val*m+m := Nat.add_le_add_left hSize _
          _ = (i.val+1)*m := by rw [Nat.add_mul,Nat.one_mul]
          _ ≤ 7*m := Nat.mul_le_mul_right _ i.isLt
      have hGlobal : syndromeGridActive (7*b) width (i.val*m+g) := by
        refine ⟨hActive.1,?_⟩
        change a*(i.val*m+g+1) ≤ 7*b
        simpa only [hm] using (Nat.mul_le_mul_left a hLocal).trans (show a*(7*m) ≤ 7*b by rw [hm]; ring_nf; omega)
      have hAt : start+a*(i.val*m+g) = start+i.val*b+a*g := by rw [hm]; ring
      exact hAt ▸ h width (i.val*m+g) hw hGlobal
    · have hb : 0 < 7^v := Nat.pow_pos (by decide)
      have hTop : syndromeGridActive (7*7^v) (7^v) 0 := by
        refine ⟨?_,by simp⟩
        rw [Nat.clog_pow 7 v (by decide)]
      simpa only [Nat.mul_zero,Nat.add_zero] using h (7^v) 0 hb hTop
  · rintro ⟨hInner,hTop⟩ width g hw hActive
    let a := 7*width
    let b := 7^v
    have ha : 0 < a := by dsimp only [a]; omega
    have hSize : a*(g+1) ≤ 7*b := hActive.2
    have hwidth : width ≤ b := by
      have hFirst : a ≤ a*(g+1) := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left a (show 1 ≤ g+1 by omega)
      have hh := hFirst.trans hSize
      dsimp only [a] at hh
      omega
    by_cases hEq : width = b
    · have hg : g = 0 := by
        have h : (7*b)*(g+1) ≤ (7*b)*1 := by simpa only [a,hEq,Nat.mul_one] using hSize
        have hb : 0 < b := Nat.pow_pos (by decide)
        have := Nat.le_of_mul_le_mul_left h (show 0 < 7*b by omega)
        omega
      simpa only [hEq,hg,Nat.mul_zero,Nat.add_zero,b] using hTop
    · obtain ⟨m,hm⟩ := gridWidth_dvd_pow v width hActive.1 (lt_of_le_of_ne hwidth hEq)
      change b = a*m at hm
      have hmPos : 0 < m := by
        have hB : 0 < b := Nat.pow_pos (by decide)
        by_contra h
        have hz : m = 0 := by omega
        rw [hm,hz,Nat.mul_zero] at hB
        omega
      have hWide : g+1 ≤ 7*m := by
        apply Nat.le_of_mul_le_mul_left _ ha
        exact hSize.trans (by rw [hm]; ring_nf; omega)
      have hIx : g/m < 7 := (Nat.div_lt_iff_lt_mul hmPos).mpr (by omega)
      have hRem : g % m + 1 ≤ m := Nat.mod_lt _ hmPos
      let i : Fin 7 := ⟨g/m,hIx⟩
      have hShifted : syndromeGridActive b width (g%m) :=
        ⟨hActive.1,hm ▸ Nat.mul_le_mul_left a hRem⟩
      have hAt : start+i.val*b+a*(g%m) = start+a*g := by
        rw [hm]
        change start+(g/m)*(a*m)+a*(g%m) = _
        calc
          _ = start+a*(g%m + m*(g/m)) := by ring
          _ = _ := by rw [Nat.mod_add_div]
      exact hAt ▸ hInner i width (g%m) hw hShifted

/-- Every active node in the public grid checks exactly one of the
concatenated Steane code's syndrome conditions. -/
theorem syndromeGridPass_iff (raw : Str) (start v : ℕ) :
    syndromeGridPass raw start (7^v) ↔ reportSlice raw start (7^v) ∈ binDual (checks v) := by
  induction v generalizing start with
  | zero =>
    change syndromeGridPass raw start 1 ↔ reportSlice raw start 1 ∈ binDual (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2))
    constructor
    · intro _ y hy
      simp [(Submodule.mem_bot (ZMod 2)).mp hy]
    · intro _ width i hw hh
      have hFirst : 7*width ≤ 7*width*(i+1) := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (7*width) (show 1 ≤ i+1 by omega)
      have := hFirst.trans hh.2
      omega
  | succ v ih => rw [syndromeGridPass_succ,reportSlice_checks_succ_iff]; simp only [ih]

private theorem conjunction_polytime : PolyTimeComputable (fun w : Str => [w.all id]) := by
  have hFold (a : Bool) (w : Str) : w.foldl Bool.and a = (a && w.all id) := by
    induction w generalizing a with
    | nil => simp
    | cons b rest ih => simp [ih,Bool.and_assoc]
  have h : (fun w : Str => [w.foldl Bool.and true]) = (fun w : Str => [w.all id]) := by
    funext w
    simp [hFold]
  exact h ▸ FiniteStateReadout.polytime Bool.and (fun b => [b]) true

open Classical in
/-- The complete public syndrome computation for the actual concatenated
Steane code, expressed as a polynomial-time operation on its unary width. -/
theorem concatenatedSyndromeCheck_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ raw start v,
    f (tup [raw,unary start,unary (7^v)]) = [decide (reportSlice raw start (7^v) ∈ binDual (checks v))] := by
  obtain ⟨grid,hGrid,hg⟩ := syndromeGrid_polytime
  refine ⟨(fun w : Str => [w.all id]) ∘ grid,conjunction_polytime.comp hGrid,?_⟩
  intro raw start v
  let n := 7^v
  let rows := (List.range n).flatMap (fun w => (List.range n).map (syndromeGridBit raw start n (w+1)))
  have hPass : rows.all id = true ↔ syndromeGridPass raw start n := by
    rw [List.all_eq_true]
    constructor
    · intro h width i hw hActive
      obtain ⟨hw',hi⟩ := gridActive_position_lt n width i hw hActive
      have hW : width-1 ∈ List.range n := List.mem_range.mpr (by omega)
      have hI : i ∈ List.range n := List.mem_range.mpr hi
      have hIndex : width-1+1 = width := by omega
      have hBit : syndromeGridBit raw start n width i ∈ rows := by
        apply List.mem_flatMap.mpr
        refine ⟨width-1,hW,?_⟩
        rw [hIndex]
        exact List.mem_map_of_mem hI
      simpa only [id_eq,syndromeGridBit,if_pos hActive,decide_eq_true_eq] using h _ hBit
    · intro h b hb
      obtain ⟨width,_,hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
      by_cases hActive : syndromeGridActive n (width+1) i
      · simpa only [id_eq,syndromeGridBit,if_pos hActive,decide_eq_true_eq] using h (width+1) i (by omega) hActive
      · simp [syndromeGridBit,hActive]
  change [(grid (tup [raw,unary start,unary n])).all id] = _
  rw [hg]
  have hBit : rows.all id = decide (reportSlice raw start n ∈ binDual (checks v)) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact hPass.trans (syndromeGridPass_iff raw start v)
  exact congrArg (fun b => [b]) hBit

end QSampVerif.Steane
