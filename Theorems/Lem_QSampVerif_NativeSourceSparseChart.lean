import Theorems.Lem_QSampVerif_NativeSourceSparseChartBranch
import Theorems.Lem_QSampVerif_HNNativeSourceChronology

set_option autoImplicit false
set_option maxRecDepth 10500
set_option maxHeartbeats 3350000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePacket

private theorem anchoredBody_strictMono {n m : ℕ} (e : Fin n ↪ Fin m) (he : StrictMono e) :
    StrictMono (nativeAnchoredBodyPlacement e) := by
  intro i j hij
  refine Fin.lastCases (fun h => ?_) (fun a h => ?_) i hij
  · have hy := j.isLt
    change n < j.val at h
    omega
  · refine Fin.lastCases (fun _ => ?_) (fun b h => ?_) j h
    · change nativeAnchoredBodyPlacement e (coreWire n 1 a) <
        nativeAnchoredBodyPlacement e (packetWire n 1 0)
      rw [nativeAnchoredBodyPlacement_data,nativeAnchoredBodyPlacement_tag]
      exact (e a).isLt
    · change nativeAnchoredBodyPlacement e (coreWire n 1 a) <
        nativeAnchoredBodyPlacement e (coreWire n 1 b)
      rw [nativeAnchoredBodyPlacement_data,nativeAnchoredBodyPlacement_data]
      exact he (show a < b from h)

/-- Extending the active retained chart across omitted attempt slots
preserves the gate compiler's physical ordering. -/
theorem retainedChartPlacement_strictMono {n m : ℕ} (e : Fin n ↪ Fin m) (he : StrictMono e) :
    StrictMono (retainedChartPlacement e) := by
  intro i j hij
  have hs := anchoredBody_strictMono e he
  rcases selector_body_clean_cover (n+1) regularTagCount i with ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩
  all_goals
    rcases selector_body_clean_cover (n+1) regularTagCount j with ⟨b,rfl⟩ | ⟨b,rfl⟩ | ⟨b,rfl⟩
  all_goals simp only [retainedChartPlacement_selector,retainedChartPlacement_body,retainedChartPlacement_clean]
  · exact hij
  · change a.val < regularTagCount+(nativeAnchoredBodyPlacement e b).val
    have ha := a.isLt
    omega
  · change a.val < regularTagCount+(m+1)+b.val
    have ha := a.isLt
    omega
  · change regularTagCount+a.val < b.val at hij
    have hb := b.isLt
    omega
  · change regularTagCount+a.val < regularTagCount+b.val at hij
    have h : a < b := by omega
    change regularTagCount+(nativeAnchoredBodyPlacement e a).val < regularTagCount+(nativeAnchoredBodyPlacement e b).val
    exact Nat.add_lt_add_left (hs h) _
  · change regularTagCount+(nativeAnchoredBodyPlacement e a).val < regularTagCount+(m+1)+b.val
    have ha := (nativeAnchoredBodyPlacement e a).isLt
    omega
  · change regularTagCount+(n+1)+a.val < b.val at hij
    have hb := b.isLt
    omega
  · change regularTagCount+(n+1)+a.val < regularTagCount+b.val at hij
    have hb := b.isLt
    omega
  · change regularTagCount+(n+1)+a.val < regularTagCount+(n+1)+b.val at hij
    change regularTagCount+(m+1)+a.val < regularTagCount+(m+1)+b.val
    omega

/-- Number of actual retained positions among the completed attempts. -/
def nativeSparseChartCount (retain : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | j+1 => if retain j then nativeSparseChartCount retain j+1 else nativeSparseChartCount retain j

/-- Embed the chronologically retained chart in the original attempt
layout. Every skipped attempt contributes only its blank extra bank. -/
def nativeSparseHistoryChart (n : ℕ) (retain : ℕ → Bool) :
    ∀ j, Fin (nativeSourceWidth n (nativeSparseChartCount retain j)) ↪ Fin (nativeSourceWidth n j)
  | 0 => Function.Embedding.refl _
  | j+1 =>
    let E := nativeSparseHistoryChart n retain j
    if h : retain j then
      (finCongr (by simp [nativeSparseChartCount,h])).toEmbedding.trans (retainedChartPlacement E)
    else
      (finCongr (by simp [nativeSparseChartCount,h])).toEmbedding.trans
        (E.trans (regularTagInputWire (nativeSourceWidth n j)))

theorem nativeSparseHistoryChart_strictMono (n : ℕ) (retain : ℕ → Bool) (j : ℕ) :
    StrictMono (nativeSparseHistoryChart n retain j) := by
  induction j with
  | zero => exact strictMono_id
  | succ j ih =>
    simp only [nativeSparseHistoryChart]
    split
    · exact (retainedChartPlacement_strictMono _ ih).comp (fun _ _ h => h)
    · have hIn : StrictMono (regularTagInputWire (nativeSourceWidth n j)) := by
        intro a b hab
        change regularTagCount+a.val < regularTagCount+b.val
        exact Nat.add_lt_add_left hab _
      exact (hIn.comp ih).comp (fun _ _ h => h)

private theorem nativeSourceLiveCore_cast (n u v : ℕ) (h : u = v) (a : Fin n) :
    (finCongr (congrArg (nativeSourceWidth n) h)).toEmbedding (nativeSourceLiveCore n u a) = nativeSourceLiveCore n v a := by
  subst v
  rfl

theorem nativeSparseHistoryChart_core (n : ℕ) (retain : ℕ → Bool) (j : ℕ) :
    (nativeSourceLiveCore n (nativeSparseChartCount retain j)).trans (nativeSparseHistoryChart n retain j) =
      nativeSourceLiveCore n j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    apply Function.Embedding.ext
    intro a
    simp only [nativeSparseHistoryChart]
    split
    · rename_i h
      have hCount : nativeSparseChartCount retain (j+1) = nativeSparseChartCount retain j+1 := by
        simp [nativeSparseChartCount,h]
      have hOld := congrFun (congrArg DFunLike.coe ih) a
      change _ = regularTagInputWire (nativeSourceWidth n j) (nativeSourceLiveCore n j a)
      simp only [Function.Embedding.trans_apply]
      rw [nativeSourceLiveCore_cast n _ _ hCount a]
      change retainedChartPlacement (nativeSparseHistoryChart n retain j)
        (regularTagInputWire _ (nativeSourceLiveCore n (nativeSparseChartCount retain j) a)) = _
      rw [retainedChartPlacement_originalData]
      exact congrArg (regularTagInputWire (nativeSourceWidth n j)) hOld
    · rename_i h
      have hCount : nativeSparseChartCount retain (j+1) = nativeSparseChartCount retain j := by
        simp [nativeSparseChartCount,h]
      have hOld := congrFun (congrArg DFunLike.coe ih) a
      change _ = regularTagInputWire (nativeSourceWidth n j) (nativeSourceLiveCore n j a)
      simp only [Function.Embedding.trans_apply]
      rw [nativeSourceLiveCore_cast n _ _ hCount a]
      exact congrArg (regularTagInputWire (nativeSourceWidth n j)) hOld

theorem nativeSparseHistoryChart_growing (n : ℕ) (retain : ℕ → Bool) (j : ℕ) (h : retain j = true) :
    let hCount : nativeSparseChartCount retain (j+1) = nativeSparseChartCount retain j+1 := by
      simp [nativeSparseChartCount,h]
    (finCongr (congrArg (nativeSourceWidth n) hCount.symm)).toEmbedding.trans (nativeSparseHistoryChart n retain (j+1)) =
      retainedChartPlacement (nativeSparseHistoryChart n retain j) := by
  intro hCount
  apply Function.Embedding.ext
  intro u
  simp only [nativeSparseHistoryChart,dif_pos h,Function.Embedding.trans_apply,Equiv.toEmbedding_apply]
  exact congrArg _ ((finCongr (congrArg (nativeSourceWidth n) hCount)).apply_symm_apply u)

theorem nativeSparseHistoryChart_stationary (n : ℕ) (retain : ℕ → Bool) (j : ℕ) (h : ¬retain j = true) :
    let hCount : nativeSparseChartCount retain (j+1) = nativeSparseChartCount retain j := by
      simp [nativeSparseChartCount,h]
    (finCongr (congrArg (nativeSourceWidth n) hCount.symm)).toEmbedding.trans (nativeSparseHistoryChart n retain (j+1)) =
      (nativeSparseHistoryChart n retain j).trans (regularTagInputWire (nativeSourceWidth n j)) := by
  intro hCount
  apply Function.Embedding.ext
  intro u
  simp only [nativeSparseHistoryChart,dif_neg h,Function.Embedding.trans_apply,Equiv.toEmbedding_apply]
  exact congrArg (fun w => regularTagInputWire _ (nativeSparseHistoryChart n retain j w))
    ((finCongr (congrArg (nativeSourceWidth n) hCount)).apply_symm_apply u)

end QSampVerif.HNTest.NativeLabel
