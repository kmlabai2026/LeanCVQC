import Theorems.Lem_QSampVerif_PriorityCompare
import Theorems.Lem_QSampVerif_PriorityShuffle
import Theorems.Lem_QSampVerif_UnaryTupleLookup
import Theorems.Lem_QSampVerif_NativeTemplateStream

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval

private theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp only [List.getElem_map,List.getElem_finRange,List.getElem_range]
    rfl

private theorem priorityTally (n : ℕ) (p : Fin n → Bool) :
    (List.finRange n).flatMap (fun j => unary (if p j then 1 else 0)) =
      unary (Finset.univ.filter fun j => p j).card := by
  have hTally (js : List (Fin n)) : js.flatMap (fun j => unary (if p j then 1 else 0)) =
      unary (js.filter p).length := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      simp only [List.flatMap_cons,ih]
      cases h : p j <;> simp [h,unary,List.replicate_succ]
  rw [hTally]
  congr 1
  have hSet : ((List.finRange n).filter p).toFinset = Finset.univ.filter (fun j => p j) := by
    ext j
    simp
  rw [← hSet]
  exact (List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p)).symm

/-- Turn independently supplied equal-width fair words into the private
permutation table by tallying every pairwise comparison. All indices and
tallies are at most the number of supplied words. -/
theorem priorityRanks_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (width n : ℕ) (p : Fin n → Fin (2^width)),
      f (tup [tup (List.ofFn fun i => thresholdBits width (p i).val),unary n]) =
        tup (List.ofFn fun i => unary (priorityOrder p i).val) := by
  obtain ⟨before,hBefore,hb⟩ := priorityPredecessor_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let words := field 0 ∘ field 0
  let chosen := field 1 ∘ field 0
  let compareWord (f : Str → Str) (w : Str) := lookup (tup [f w,words w])
  have hWord {f : Str → Str} (hf : PolyTimeComputable f) : PolyTimeComputable (compareWord f) :=
    hLookup.comp (hf.tup2 ((hField 0).comp (hField 0)))
  let pair (w : Str) := tup [compareWord (field 1) w,compareWord chosen w,field 1 w,chosen w]
  have hChosen : PolyTimeComputable chosen := (hField 1).comp (hField 0)
  have hPair : PolyTimeComputable pair := by
    apply UnaryTupleArithmetic.tuple_polytime [compareWord (field 1),compareWord chosen,field 1,chosen]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hWord (hField 1)
    · exact hWord hChosen
    · exact hField 1
    · exact hChosen
  obtain ⟨count,hCount,hc⟩ := NativeTemplateStream.indexedRows_polytime (hBefore.comp hPair)
  let packet (w : Str) := tup [tup [words w,field 1 w],chosen w]
  have hPacket : PolyTimeComputable packet := (((hField 0).comp (hField 0)).tup2 (hField 1)).tup2 hChosen
  let rank := selfDelim ∘ count ∘ packet
  have hRank : PolyTimeComputable rank := StringTransducers.selfDelim_polytime.comp (hCount.comp hPacket)
  obtain ⟨emit,hEmit,hs⟩ := NativeTemplateStream.indexedRows_polytime hRank
  let identity := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdentity : PolyTimeComputable identity := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => emit (tup [identity w,field 1 w]),hEmit.comp (hIdentity.tup2 (hField 1)),?_⟩
  intro width n p
  let items := List.ofFn fun i => thresholdBits width (p i).val
  let payload := tup items
  let header := tup [payload,unary n]
  have hPairEq (i j : Fin n) : pair (tup [tup [payload,unary i.val],unary j.val]) =
      tup [thresholdBits width (p j).val,thresholdBits width (p i).val,unary j.val,unary i.val] := by
    let inner := tup [payload,unary i.val]
    let w := tup [inner,unary j.val]
    have hw : field 0 w = inner := hF 0 ![inner,unary j.val]
    have hj : field 1 w = unary j.val := hF 1 ![inner,unary j.val]
    have hWords : words w = payload := by
      change field 0 (field 0 w) = _
      rw [hw]
      exact hF 0 ![payload,unary i.val]
    have hi : chosen w = unary i.val := by
      change field 1 (field 0 w) = _
      rw [hw]
      exact hF 1 ![payload,unary i.val]
    have hAt (k : Fin n) : lookup (tup [unary k.val,payload]) = thresholdBits width (p k).val := by
      have hk : k.val < items.length := by simpa only [items,List.length_ofFn] using k.isLt
      rw [show payload = tup items from rfl,hl _ _ hk]
      simp only [items,List.getElem_ofFn]
    change pair w = _
    dsimp only [pair,compareWord]
    rw [hWords,hi,hj,hAt i,hAt j]
  have hRankEq (i : Fin n) : rank (tup [header,unary i.val]) = selfDelim (unary (priorityRank p i)) := by
    let w := tup [header,unary i.val]
    have h0 : field 0 w = header := hF 0 ![header,unary i.val]
    have h1 : field 1 w = unary i.val := hF 1 ![header,unary i.val]
    have hPacketEq : packet w = tup [tup [payload,unary i.val],unary n] := by
      dsimp only [packet,words,chosen,Function.comp_apply]
      rw [h0,h1,show field 0 header = payload from hF 0 ![payload,unary n],
        show field 1 header = unary n from hF 1 ![payload,unary n]]
    change selfDelim (count (packet w)) = _
    rw [hPacketEq,hc,← map_val_finRange n,List.flatMap_map]
    change selfDelim ((List.finRange n).flatMap (fun j => before (pair (tup [tup [payload,unary i.val],unary j.val])))) = _
    congr 1
    have hBit (j : Fin n) : before (pair (tup [tup [payload,unary i.val],unary j.val])) =
        unary (if decide (priorityBefore p j i) then 1 else 0) := by
      rw [hPairEq,hb _ _ _ _ (by simp),thresholdNumber_thresholdBits _ _ (p j).isLt,
        thresholdNumber_thresholdBits _ _ (p i).isLt]
      simp only [decide_eq_true_eq,priorityBefore,Fin.ext_iff]
      rfl
    rw [List.flatMap_congr (fun j _ => hBit j)]
    simpa only [priorityRank,decide_eq_true_eq] using priorityTally n (fun j => decide (priorityBefore p j i))
  have hId : identity header = header := by simp [identity,StringTransducers.rewriteBits]
  change emit (tup [identity header,field 1 header]) = _
  rw [hId,show field 1 header = unary n from hF 1 ![payload,unary n],hs,← map_val_finRange n,List.flatMap_map]
  change (List.finRange n).flatMap (fun i => rank (tup [header,unary i.val])) = _
  rw [List.flatMap_congr (fun i _ => hRankEq i),List.ofFn_eq_map]
  simp only [tup,List.flatMap_map,priorityOrder_val]

end QSampVerif
