import Theorems.Lem_QSampVerif_NativeDistillationKeyReplay
import Theorems.Lem_QSampVerif_NativeDistillationTreeProgram

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.Distillation

private def base4Digit (i level : ℕ) : ℕ := i/4^level%4

private theorem lower_base4Digit (i height : ℕ) (level : Fin height) :
    base4Digit i level.val = base4Digit (i%4^height) level.val := by
  let t := 4^level.val
  let q := i/4^height
  let r := i%4^height
  have ht : 0 < t := Nat.pow_pos (by decide)
  have hh : height = level.val+(height-(level.val+1))+1 := by have := level.isLt; omega
  have hMultiple : 4^height*q = t*(4*(4^(height-(level.val+1))*q)) := by
    have hPow : 4^height = (4^level.val*4^(height-(level.val+1)))*4 := by
      rw [← pow_add,← pow_succ,← hh]
    rw [hPow]
    dsimp only [t]
    ac_rfl
  have hi : r+4^height*q = i := Nat.mod_add_div i (4^height)
  change i/t%4 = r/t%4
  calc
    _ = (r+t*(4*(4^(height-(level.val+1))*q)))/t%4 := by rw [← hMultiple,hi]
    _ = _ := by rw [Nat.add_mul_div_left _ _ ht,Nat.add_mul_mod_self_left]

private theorem survivorOffsets_bound (stride height : ℕ) (hs : stride < 4) (i : ℕ)
    (hi : i ∈ distillationSurvivorOffsets stride height) : i < 4^height := by
  induction height generalizing i with
  | zero =>
    have h : i = 0 := by simpa [distillationSurvivorOffsets] using hi
    simp [h]
  | succ height ih =>
    rw [distillationSurvivorOffsets,List.mem_append] at hi
    rcases hi with h | h
    · exact (ih i h).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      calc
        _ < stride*4^height+4^height := Nat.add_lt_add_left (ih j hj) _
        _ = (stride+1)*4^height := by rw [Nat.succ_mul]
        _ ≤ 4^(height+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hs

private theorem survivorOffsets_order (stride height : ℕ) (h0 : 0 < stride) (h4 : stride < 4) :
    (distillationSurvivorOffsets stride height).Pairwise (· < ·) := by
  induction height with
  | zero => simp [distillationSurvivorOffsets]
  | succ height ih =>
    rw [distillationSurvivorOffsets,List.pairwise_append,List.pairwise_map]
    refine ⟨ih,ih.imp (fun h => Nat.add_lt_add_left h _),?_⟩
    intro a ha b hb
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    have hA := survivorOffsets_bound stride height h4 a ha
    have hUpper : 4^height ≤ stride*4^height :=
      Nat.le_mul_of_pos_left (4^height) h0
    omega

private theorem survivorOffsets_digits (stride height : ℕ) (h4 : stride < 4) (i : ℕ) :
    i ∈ distillationSurvivorOffsets stride height ↔
      i < 4^height ∧ ∀ level : Fin height, base4Digit i level.val = 0 ∨ base4Digit i level.val = stride := by
  induction height generalizing i with
  | zero => simp [distillationSurvivorOffsets]
  | succ height ih =>
    let w := 4^height
    let q := i/w
    let r := i%w
    have hw : 0 < w := Nat.pow_pos (by decide)
    have hr : r < w := Nat.mod_lt _ hw
    have hi : r+w*q = i := Nat.mod_add_div i w
    have hTop : i < 4^(height+1) → base4Digit i height = q := by
      intro h
      have hq : q < 4 := (Nat.div_lt_iff_lt_mul hw).2 (by simpa only [pow_succ',w] using h)
      exact Nat.mod_eq_of_lt hq
    constructor
    · intro hMem
      have hBound := survivorOffsets_bound stride (height+1) h4 i hMem
      refine ⟨hBound,?_⟩
      rw [distillationSurvivorOffsets,List.mem_append] at hMem
      have hChild : r ∈ distillationSurvivorOffsets stride height ∧ (q = 0 ∨ q = stride) := by
        rcases hMem with h | h
        · have hlt := survivorOffsets_bound stride height h4 i h
          have hr' : r = i := Nat.mod_eq_of_lt hlt
          exact ⟨hr'.symm ▸ h,Or.inl (Nat.div_eq_of_lt hlt)⟩
        · obtain ⟨j,hj,he⟩ := List.mem_map.mp h
          have hj' : j < w := survivorOffsets_bound stride height h4 j hj
          have hEq : i = j+w*stride := by rw [← he]; ac_rfl
          have hrj : r = j := by
            change i%w = j
            rw [hEq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj']
          have hqj : q = stride := by
            change i/w = stride
            rw [hEq,Nat.add_mul_div_left _ _ hw,Nat.div_eq_of_lt hj',Nat.zero_add]
          exact ⟨hrj.symm ▸ hj,Or.inr hqj⟩
      intro level
      by_cases hLevel : level.val < height
      · let l : Fin height := ⟨level.val,hLevel⟩
        have hLow : base4Digit i level.val = base4Digit r l.val := lower_base4Digit i height l
        rw [hLow]
        exact ((ih r).mp hChild.1).2 l
      · have he : level.val = height := by have := level.isLt; omega
        rw [he,hTop hBound]
        exact hChild.2
    · rintro ⟨hBound,hChecks⟩
      have hq : q = 0 ∨ q = stride := by
        have h := hChecks (Fin.last height)
        change base4Digit i height = 0 ∨ base4Digit i height = stride at h
        rwa [hTop hBound] at h
      have hChild : r ∈ distillationSurvivorOffsets stride height := (ih r).mpr ⟨hr,fun level => by
        have hLow : base4Digit i level.val = base4Digit r level.val := lower_base4Digit i height level
        have h := hChecks level.castSucc
        change base4Digit i level.val = 0 ∨ base4Digit i level.val = stride at h
        rwa [hLow] at h⟩
      rw [distillationSurvivorOffsets,List.mem_append]
      rcases hq with hq | hq
      · have he : r = i := by rwa [hq,Nat.mul_zero,Nat.add_zero] at hi
        exact Or.inl (he ▸ hChild)
      · apply Or.inr
        refine List.mem_map.mpr ⟨r,hChild,?_⟩
        calc
          _ = r+w*q := by rw [hq]; ac_rfl
          _ = i := hi

/-- A live pad uses precisely the leaves whose base-four address has only
zero digits or the chosen one-step survivor stride. The scan retains their
original order, so it is also an exact list arithmetic implementation. -/
theorem distillationSurvivorOffsets_eq_scan (stride height : ℕ) (h0 : 0 < stride) (h4 : stride < 4) :
    distillationSurvivorOffsets stride height =
      (List.range (4^height)).filter (fun i => decide (∀ level : Fin height,
        i/4^level.val%4 = 0 ∨ i/4^level.val%4 = stride)) := by
  apply List.Pairwise.eq_of_mem_iff (survivorOffsets_order stride height h0 h4)
    (List.pairwise_lt_range.filter _)
  intro i
  rw [survivorOffsets_digits stride height h4 i,List.mem_filter,List.mem_range,decide_eq_true_eq]
  rfl

end QSampVerif.Distillation
