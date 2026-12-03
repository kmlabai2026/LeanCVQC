import Theorems.Lem_QSampVerif_ProtocolTargetCCZViewRuntime
import Theorems.Lem_QSampVerif_ProtocolCCZViewCallbacks

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TriorthogonalCCZ

/-- Taking a longer transcript prefix leaves each previously completed
native check on its exact original clipped reply. -/
theorem targetNativeReplay_take {S : Type} (advance : ℕ → Str → S → Option S)
    (seed : Option S) (first count cap k : ℕ) (tr : List (Str × Str)) (h : first+count ≤ k) :
    (List.range count).foldl (fun s r => s.bind fun st =>
      advance r (((((tr.take k)[first+r]?).map Prod.snd).getD []).take cap) st) seed =
    (List.range count).foldl (fun s r => s.bind fun st =>
      advance r ((((tr[first+r]?).map Prod.snd).getD []).take cap) st) seed := by
  have hFold (rs : List ℕ) (hRs : ∀ r ∈ rs,r < count) (s : Option S) :
      rs.foldl (fun s r => s.bind fun st =>
        advance r (((((tr.take k)[first+r]?).map Prod.snd).getD []).take cap) st) s =
      rs.foldl (fun s r => s.bind fun st =>
        advance r ((((tr[first+r]?).map Prod.snd).getD []).take cap) st) s := by
    induction rs generalizing s with
    | nil => rfl
    | cons r rest ih =>
      simp only [List.foldl_cons]
      have hr := hRs r List.mem_cons_self
      rw [List.getElem?_take_of_lt (show first+r < k by omega)]
      exact ih (fun _ ht => hRs _ (List.mem_cons_of_mem _ ht)) _
  exact hFold _ (fun _ hr => List.mem_range.mp hr) _

/-- A full accepted target CCZ cannot have rejected at an earlier
native cut on the same clipped replies. -/
theorem targetNativeReplay_prefix_accepted {S : Type} (advance : ℕ → Str → S → Option S)
    (seed : Option S) (first count total cap k : ℕ) (tr : List (Str × Str)) (hCount : count ≤ total)
    (hFit : first+count ≤ k)
    (hAccepted : ((List.range total).foldl (fun s r => s.bind fun st =>
      advance r ((((tr[first+r]?).map Prod.snd).getD []).take cap) st) seed).isSome = true) :
    ((List.range count).foldl (fun s r => s.bind fun st =>
      advance r (((((tr.take k)[first+r]?).map Prod.snd).getD []).take cap) st) seed).isSome = true := by
  rw [targetNativeReplay_take advance seed first count cap k tr hFit]
  let step (s : Option S) (r : ℕ) := s.bind fun st =>
    advance r ((((tr[first+r]?).map Prod.snd).getD []).take cap) st
  change ((List.range total).foldl step seed).isSome = true at hAccepted
  change ((List.range count).foldl step seed).isSome = true
  have hRange : List.range total = List.range count ++ (List.range total).drop count := by
    have he := List.take_append_drop count (List.range total)
    rw [List.take_range,Nat.min_eq_left hCount] at he
    exact he.symm
  rw [hRange,List.foldl_append] at hAccepted
  cases hNow : (List.range count).foldl step seed with
  | some s => rfl
  | none =>
    have hNone (rs : List ℕ) : rs.foldl step none = none := by
      induction rs with
      | nil => rfl
      | cons r rs ih => exact ih
    rw [hNow,hNone] at hAccepted
    contradiction

/-- The retained pad/member state from Section 10 is constant once all
of its rounds have been recorded. -/
theorem TriorthogonalCCZ.NativeCCZRun.stateAt_take_completed {v depth ambient : ℕ}
    (R : NativeCCZRun v depth ambient) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (first cap k : ℕ) (tr : List (Str × Str)) (hDone : first+R.horizon ≤ k) (hFit : k ≤ tr.length) :
    R.stateAt split tracks first cap (tr.take k) = R.stateAt split tracks first cap tr := by
  unfold NativeCCZRun.stateAt
  have hLen : (tr.take k).length = k := by rw [List.length_take,Nat.min_eq_left hFit]
  rw [hLen,Nat.min_eq_right (by omega),Nat.min_eq_right (by omega : R.horizon ≤ tr.length-first)]
  exact targetNativeReplay_take (R.advance split tracks) _ first R.horizon cap k tr hDone

end QSampVerif
