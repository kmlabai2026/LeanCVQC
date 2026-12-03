import Theorems.Lem_QSampVerif_CCZNativeGlobalPlacement
import Theorems.Lem_QSampVerif_CCZNativeSelectedLeafLookup

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 2200000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- The accepted original magic-state job contains every independently
placed leaf, in the public tree's leaf order. -/
theorem leafRecord (i : Fin (14^depth)) :
    ∃ (leaves : List Str) (key : Str)
      (hJob : (cczGlobalLeafJob depth before after).val < P.roster.length) (hLeaf : i.val < leaves.length),
      P.roster[(cczGlobalLeafJob depth before after).val] = tup leaves ∧
      leaves[i.val] = tup [wireList (List.ofFn fun j : Fin (3*(3*7^v)) =>
        let r := (finProdFinEquiv : Fin 3 × Fin (3*7^v) ≃ Fin (3*(3*7^v))).symm j
        P.place (.inl (i,r.1),r.2)), key] := by
  let jobs := cczGlobalJobs depth before after
  let J := cczGlobalLeafJob depth before after
  let L := preparationRosterLeafPlacement v depth P.bits P.base ambient P.sourceRounds P.π
    jobs P.tapes P.keys P.tapes_length P.dataFits P.keysFit J
  have hKind : jobs[J] = .ccz := cczGlobalLeafJob_kind depth before after
  have hCount := preparationRosterLeafPlacement_count v depth P.bits P.base ambient P.sourceRounds P.π
    jobs P.tapes P.keys P.tapes_length P.dataFits P.keysFit J
  have hSel : L.selected.length = 14^depth := hCount.trans (by rw [hKind]; rfl)
  have hWidth : 3*(3*7^v) = jobs[J].resourceRows v := by rw [hKind]; rfl
  let atLeaf : Fin L.selected.length := Fin.cast hSel.symm i
  let bank := preparationSelectedRunBank jobs[J] v P.base L.first P.copies P.keys L.selected
  let key := tup ((P.keys.drop (mbqcTerminalKeyIndex P.copies (L.copyIndex atLeaf).val 0)).take (jobs[J].resourceRows v))
  have hJob : J.val < P.roster.length := by
    simpa only [roster,preparationSelectedRosterBank,List.length_map,List.length_range] using J.isLt
  have hLeaf : i.val < bank.length := by
    simp only [bank,preparationSelectedRunBank,List.length_map,hSel]
    exact i.isLt
  refine ⟨bank,key,hJob,hLeaf,?_,?_⟩
  · simp only [roster,preparationSelectedRosterBank,List.getElem_map,List.getElem_range]
    rw [List.getD_eq_getElem _ _ J.isLt]
    rfl
  · have hAt := L.record_eq P.keys atLeaf
    change bank[i.val] = tup [wireList (List.ofFn fun r => L.placement (atLeaf,r)),key] at hAt
    rw [hAt]
    congr 2
    have hPlace (r : Fin (3*(3*7^v))) : L.placement (atLeaf,Fin.cast hWidth r) =
        P.place (.inl (i,(finProdFinEquiv.symm r : Fin 3 × Fin (3*7^v)).1),
          (finProdFinEquiv.symm r : Fin 3 × Fin (3*7^v)).2) := by
      have he := Equiv.apply_symm_apply (finProdFinEquiv : Fin 3 × Fin (3*7^v) ≃ Fin (3*(3*7^v))) r
      change L.placement (atLeaf,Fin.cast hWidth r) =
        L.placement (atLeaf,Fin.cast hWidth (finProdFinEquiv (finProdFinEquiv.symm r : Fin 3 × Fin (3*7^v))))
      rw [he]
    have hList : (List.ofFn fun r : Fin (3*(3*7^v)) => L.placement (atLeaf,Fin.cast hWidth r)) =
        List.ofFn (fun r : Fin (jobs[J].resourceRows v) => L.placement (atLeaf,r)) := by
      exact List.ofFn_congr hWidth _
    rw [← hList]
    exact congrArg wireList (congrArg List.ofFn (funext hPlace))

end CCZGlobalPreparationLayout

/-- Polynomial time lookup of the three actual accepted original leaf
packets in the globally placed CCZ preparation. -/
theorem cczGlobalLeafRows_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
      (P : CCZGlobalPreparationLayout v depth ambient before after) (i : Fin (14^depth)),
      f (tup [unary (cczGlobalLeafJob depth before after).val,unary i.val,unary (3*7^v),tup P.roster]) =
        tup (List.ofFn fun r : Fin 3 => wireList (List.ofFn fun j : Fin (3*7^v) => P.place (.inl (i,r),j))) := by
  obtain ⟨f,hf,hRun⟩ := cczRosterMagicLeafRows_polytime
  refine ⟨f,hf,?_⟩
  intro v depth ambient before after P i
  obtain ⟨leaves,key,hJob,hLeaf,hJ,hL⟩ := P.leafRecord i
  exact hRun P.roster leaves key (fun (r,j) => P.place (.inl (i,r),j)) _ _ hJob hLeaf hJ hL

end QSampVerif.TriorthogonalCCZ
