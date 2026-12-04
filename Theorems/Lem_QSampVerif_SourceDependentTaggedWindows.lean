import Theorems.Lem_QSampVerif_NativeSourceFixedWindows
import Theorems.Lem_QSampVerif_RSPFixedWindowTags

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

variable {V : ℕ → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]

/-- At a retained attempt the live source chart grows once. Tests and
surplus attempts act on the chart currently carried by the prefix. -/
def dependentSourceTaggedStep (ordinary : ∀ k, ℕ → V k →ₗ[ℝ] V k)
    (retained : ∀ k, ℕ → V k →ₗ[ℝ] V (k+1)) (state : Σ k, V k) (tag : ℕ × Bool) : Σ k, V k :=
  if tag.2 then ⟨state.1+1,retained state.1 tag.1 state.2⟩
  else ⟨state.1,ordinary state.1 tag.1 state.2⟩

private theorem taggedOrdinary_fold (ordinary : ∀ k, ℕ → V k →ₗ[ℝ] V k)
    (retained : ∀ k, ℕ → V k →ₗ[ℝ] V (k+1)) (window : List ℕ) (k : ℕ) (state : V k) :
    (window.map (fun i => (i,false))).foldl (dependentSourceTaggedStep ordinary retained) ⟨k,state⟩ =
      ⟨k,nativeAttemptWindow (ordinary k) window state⟩ := by
  induction window generalizing state with
  | nil => rfl
  | cons i window ih =>
    simp only [List.map_cons,List.foldl_cons,dependentSourceTaggedStep,Bool.false_eq_true,if_false,ih]
    rfl

private def taggedWindow (window : List ℕ × ℕ) : List (ℕ × Bool) :=
  window.1.map (fun i => (i,false)) ++ [(window.2,true)]

private theorem taggedRetained_fold (ordinary : ∀ k, ℕ → V k →ₗ[ℝ] V k)
    (retained : ∀ k, ℕ → V k →ₗ[ℝ] V (k+1)) (window : List ℕ × ℕ) (k : ℕ) (state : V k) :
    (taggedWindow window).foldl (dependentSourceTaggedStep ordinary retained) ⟨k,state⟩ =
      ⟨k+1,retained k window.2 (nativeAttemptWindow (ordinary k) window.1 state)⟩ := by
  rw [taggedWindow,List.foldl_append,taggedOrdinary_fold]
  rfl

private theorem dependentWindows_fold (ordinary : ∀ k, ℕ → V k →ₗ[ℝ] V k)
    (retained : ∀ k, ℕ → V k →ₗ[ℝ] V (k+1)) (initial : V 0)
    (n : ℕ) (rows : Fin n → List ℕ × ℕ) :
    ((List.finRange n).flatMap (fun i => taggedWindow (rows i))).foldl (dependentSourceTaggedStep ordinary retained)
      ⟨0,initial⟩ =
      ⟨n,dependentChronologicalApply V initial n (fun i =>
        (retained i.val (rows i).2).comp (nativeAttemptWindow (ordinary i.val) (rows i).1))⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ_last,List.flatMap_append,List.flatMap_map,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.foldl_append]
    have h := ih (fun i => rows i.castSucc)
    rw [h,taggedRetained_fold,dependentChronologicalApply_succ]
    rfl

/-- The dependent source windows and the single physical attempt order
produce exactly the same live state, including the current chart width. -/
theorem dependentSourceKeepWindows_eq_tagged (ordinary : ∀ k, ℕ → V k →ₗ[ℝ] V k)
    (retained : ∀ k, ℕ → V k →ₗ[ℝ] V (k+1)) (initial : V 0) (windows : RSPKeepWindows) :
    let n := windows.before.length
    let state := dependentChronologicalApply V initial n (fun i =>
      (retained i.val (windows.before.get i).2).comp (nativeAttemptWindow (ordinary i.val) (windows.before.get i).1))
    windows.tagged.foldl (dependentSourceTaggedStep ordinary retained) ⟨0,initial⟩ =
      ⟨n,nativeAttemptWindow (ordinary n) windows.after state⟩ := by
  intro n state
  change ((windows.before.flatMap taggedWindow) ++ windows.after.map (fun i => (i,false))).foldl
    (dependentSourceTaggedStep ordinary retained) ⟨0,initial⟩ = _
  rw [← List.map_get_finRange windows.before,List.flatMap_map,List.foldl_append]
  rw [dependentWindows_fold ordinary retained initial n windows.before.get]
  exact taggedOrdinary_fold ordinary retained windows.after n state

end QSampVerif.HNTest.NativeLabel
