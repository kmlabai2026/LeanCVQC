import Theorems.Lem_QSampVerif_CCZNativeContextDispatch
import Theorems.Lem_QSampVerif_ProtocolCCZVerifierState
import Theorems.Lem_QSampVerif_NativeTemplateStream

set_option autoImplicit false
set_option maxRecDepth 4600
set_option maxHeartbeats 2100000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The public selections of this specific CCZ tree in the shared
chronological state, after all previously completed target CCZ trees. -/
def cczStateMembers {depth : ℕ} (first : ℕ) (state : NativeCCZVerifierState) : CCZPublicMembers depth :=
  fun node => state.member (first+(cczTreeNodeOrdinal node).val)

theorem nativeCCZPublicMemberBank_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (first depth : ℕ) (state : NativeCCZVerifierState),
      42*(first+cczDistillationNodes depth) ≤ state.controls.length →
      (∀ entry ∈ state.controls, entry.length ≤ 2) →
      f (tup [tup [unary first,state.code],unary (cczDistillationNodes depth)]) =
        tup (cczPublicMemberBank (cczStateMembers (depth := depth) first state)) := by
  obtain ⟨word,hWord,hw⟩ := nativeCCZNodeMembers_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let first := pair 0 ∘ pair 0
  let state := pair 1 ∘ pair 0
  let absolute (w : Str) := first w ++ pair 1 w
  have hAbsolute : PolyTimeComputable absolute := ((hPair 0).comp (hPair 0)).append (hPair 1)
  let one (w : Str) := selfDelim (word (tup [absolute w,state w]))
  have hOne : PolyTimeComputable one := StringTransducers.selfDelim_polytime.comp
    (hWord.comp (hAbsolute.tup2 ((hPair 1).comp (hPair 0))))
  obtain ⟨f,hf,h⟩ := NativeTemplateStream.indexedRows_polytime hOne
  refine ⟨f,hf,?_⟩
  intro root depth s hFit hWidth
  let n := cczDistillationNodes depth
  let q := tup [unary root,s.code]
  let members := cczStateMembers (depth := depth) root s
  have hAt (j : ℕ) (hj : j < n) :
      one (tup [q,unary j]) = selfDelim (cczPublicMemberWord (s.member (root+j))) := by
    let w := tup [q,unary j]
    have h0 : pair 0 w = q := hP 0 ![q,unary j]
    have h1 : pair 1 w = unary j := hP 1 ![q,unary j]
    have hState : state w = s.code := (congrArg (pair 1) h0).trans (hP 1 ![unary root,s.code])
    have hF : first w = unary root := (congrArg (pair 0) h0).trans (hP 0 ![unary root,s.code])
    have hIdx : absolute w = unary (root+j) := by
      unfold absolute
      rw [hF,h1]
      exact (List.replicate_add _ _ _).symm
    have hRange : 42*(root+j+1) ≤ s.controls.length := by omega
    change selfDelim (word (tup [absolute w,state w])) = _
    rw [hIdx,hState,hw _ _ hRange hWidth]
  change f (tup [q,unary n]) = tup (cczPublicMemberBank members)
  rw [h]
  have hBank : (List.range n).map (fun j => cczPublicMemberWord (s.member (root+j))) = cczPublicMemberBank members := by
    unfold cczPublicMemberBank
    apply List.ext_getElem
    · simp only [List.length_map,List.length_range,cczTreeNodeOrder_length,cczDistillationNodes,n]
    · intro j hj hk
      have hj' : j < (cczTreeNodeOrder depth).length := by simpa only [List.length_map] using hk
      have hOrd : (cczTreeNodeOrdinal ((cczTreeNodeOrder depth)[j]'hj')).val = j :=
        (cczTreeNodeOrder_nodup depth).idxOf_getElem j hj'
      simp only [List.getElem_map,List.getElem_range,Function.comp_def,members,cczStateMembers,hOrd]
  rw [List.flatMap_congr (fun j hj => hAt j (List.mem_range.mp hj))]
  rw [← List.flatMap_map,hBank]
  rfl

/-- Derive the concrete native step context from the actual chronological
verifier state, without a separately supplied member table. -/
theorem cczRoundPlacedContextFromState_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth)
    (k : Fin cczDistillationNodeRounds) (first : ℕ) (s : NativeCCZVerifierState),
      42*(first+cczDistillationNodes depth) ≤ s.controls.length →
      (∀ entry ∈ s.controls, entry.length ≤ 2) →
      f (tup [unary k.val,unary (4^depth),unary (cczDistillationNodes depth),unary (cczTreeNodeOrdinal node).val,
        unary before.length,unary (3*7^v),unary first,s.code,tup P.roster]) =
        P.roundPacketContext split tracks node (cczStateMembers first s) k := by
  obtain ⟨members,hMembers,hm⟩ := nativeCCZPublicMemberBank_polytime
  obtain ⟨context,hContext,hc⟩ := cczRoundPlacedContextFromOrdinal_polytime split tracks
  choose field hField hF using (fun j : Fin 9 => tupField_polytime j)
  let memberWord (w : Str) := members (tup [tup [field 6 w,field 7 w],field 2 w])
  have hMemberWord : PolyTimeComputable memberWord := hMembers.comp (((hField 6).tup2 (hField 7)).tup2 (hField 2))
  let words := [field 1,field 2,field 3,field 4,field 5,memberWord,field 8]
  let packetArgs (w : Str) := tup (words.map fun f => f w)
  have hMeta : PolyTimeComputable packetArgs := by
    apply UnaryTupleArithmetic.tuple_polytime
    intro f hf
    simp only [words,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hMemberWord
  refine ⟨fun w => context (tup [field 0 w,packetArgs w]),hContext.comp ((hField 0).tup2 hMeta),?_⟩
  intro v depth ambient before after P node k first s hFit hWidth
  let a : Fin 9 → Str := ![unary k.val,unary (4^depth),unary (cczDistillationNodes depth),unary (cczTreeNodeOrdinal node).val,
    unary before.length,unary (3*7^v),unary first,s.code,tup P.roster]
  let w := tup (List.ofFn a)
  have hA (j : Fin 9) : field j w = a j := hF j a
  have hMem : memberWord w = tup (cczPublicMemberBank (cczStateMembers (depth := depth) first s)) := by
    change members (tup [tup [field 6 w,field 7 w],field 2 w]) = _
    rw [hA,hA,hA]
    exact hm first depth s hFit hWidth
  have hMetaAt : packetArgs w = P.ordinalContextRequest node (cczStateMembers first s) := by
    change tup [field 1 w,field 2 w,field 3 w,field 4 w,field 5 w,memberWord w,field 8 w] = _
    rw [hA,hA,hA,hA,hA,hMem,hA]
    rfl
  change context (tup [field 0 w,packetArgs w]) = _
  rw [show field 0 w = unary k.val from hA 0,hMetaAt]
  exact hc P node (cczStateMembers first s) k

end QSampVerif.TriorthogonalCCZ
