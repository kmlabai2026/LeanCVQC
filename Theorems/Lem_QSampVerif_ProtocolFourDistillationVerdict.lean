import Theorems.Lem_QSampVerif_ProtocolFourDistillationRosterCommand
import Theorems.Lem_QSampVerif_ProtocolNativeFourNodeFeedback

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Distillation TrapCode HonestSourceEval UnaryTupleArithmetic

/-- Select the job, node, private endpoint order and Pauli tape at the
same indices used by the public command. Verify the raw physical reply
against the original authenticated leaf records. -/
theorem fourDistillationVerdict_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (jobs : List PreparationTreeKind) (roster : List Str) (secrets : List Bool)
      (depth v base ambient sourceRounds round : ℕ) (plans : List MBQCCopyPlan) (keys : List Str)
      (j : Fin jobs.length) (L : PreparationLeafPlacement jobs[j] v base ambient sourceRounds plans)
      (i : Fin (fourTreeNodeOrder depth).length) (_hLeaves : L.selected.length = 4^depth)
      (π : Equiv.Perm (Positions v)) (raw : Qubits (3*(jobs[j].resourceRows v))) (secret : Bool),
      round < (fourPreparationJobIndices jobs).length*distillationRounds depth →
      fourDistillationRoundAddress jobs depth round = (j.val,i.val) →
      roster.length = jobs.length →
      roster[j.val]? = some (tup (preparationSelectedRunBank jobs[j] v base L.first
        (mbqcVerifierCopies 0 0 sourceRounds plans) keys L.selected)) →
      secrets[j.val]? = some secret →
      (∀ p : Fin L.selected.length,
        mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans) (L.copyIndex p).val 0+
          jobs[j].resourceRows v ≤ keys.length) →
      (∀ w ∈ keys, w.length ≤ 2) →
      let k := jobs[j]
      let node := (fourTreeNodeOrder depth)[i]
      let key := node.replayedKeys (k.distillationOrientation v) (terminalDistillationLeaves (L.distillationBank keys))
      let updated := mixedDistillationPadUpdate (k.distillationOrientation v)
        ((fun j => (key j).1),(fun j => (key j).2))
      f (tup [preparationJobsCode jobs,unary (4^depth),unary round,
        tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),List.ofFn raw],
        tup [tup roster,tup (secrets.map fun b => [b])]]) =
        [((k.distillationChecks secret).map (PreparationTreeKind.distillationCheckAccept π
          k.distillationBlockOrientation raw updated.1 updated.2)).all id] := by
  obtain ⟨select,hSelect,hs⟩ := fourDistillationRoundAddress_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨nodeOrder,hNodeOrder,hn⟩ := fourTreeNodeOrder_polytime
  obtain ⟨kindData,hKindData,hk⟩ := preparationKindData_polytime
  obtain ⟨width,hWidth,hw⟩ := preparationResourceRows_polytime
  obtain ⟨orientation,hOrientation,ho⟩ := distillationOrientation_polytime
  obtain ⟨verify,hVerify,hv⟩ := PreparationTreeKind.nativeDistillationNodeFeedback_polytime
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose common hCommon hC using (fun j : Fin 3 => tupField_polytime j)
  let selectInput (w : Str) := tup [field 0 w,field 1 w,field 2 w]
  have hSelectInput : PolyTimeComputable selectInput := by
    apply tuple_polytime [field 0,field 1,field 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact hField _
  let address := select ∘ selectInput
  let job := pair 0 ∘ address
  let node := pair 1 ∘ address
  have hJob : PolyTimeComputable job := (hPair 0).comp (hSelect.comp hSelectInput)
  have hNode : PolyTimeComputable node := (hPair 1).comp (hSelect.comp hSelectInput)
  let index (w : Str) := lookup (tup [node w,nodeOrder (field 1 w)])
  have hIndex : PolyTimeComputable index := hLookup.comp (hNode.tup2 (hNodeOrder.comp (hField 1)))
  let kind (w : Str) := lookup (tup [job w,field 0 w])
  have hKind : PolyTimeComputable kind := hLookup.comp (hJob.tup2 (hField 0))
  let payload (j : Fin 2) := pair j ∘ field 4
  have hPayload (j : Fin 2) : PolyTimeComputable (payload j) := (hPair j).comp (hField 4)
  let chooseField (j : Fin 2) (w : Str) := lookup (tup [job w,payload j w])
  have hChoose (j : Fin 2) : PolyTimeComputable (chooseField j) := hLookup.comp (hJob.tup2 (hPayload j))
  let mode (w : Str) := kind w ++ chooseField 1 w
  have hMode : PolyTimeComputable mode := hKind.append (hChoose 1)
  let b (j : Fin 3) := common j ∘ field 3
  have hB (j : Fin 3) : PolyTimeComputable (b j) := (hCommon j).comp (hField 3)
  let blocks := common 0 ∘ kindData ∘ kind
  have hBlocks : PolyTimeComputable blocks := (hCommon 0).comp (hKindData.comp hKind)
  let geometry (w : Str) := tup [b 0 w,kind w]
  have hGeometry : PolyTimeComputable geometry := (hB 0).tup2 hKind
  let reply (w : Str) := tup [b 0 w,blocks w,b 1 w,b 2 w]
  have hReply : PolyTimeComputable reply := by
    apply tuple_polytime [b 0,blocks,b 1,b 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hB 0
    · exact hBlocks
    · exact hB 1
    · exact hB 2
  let padInput (w : Str) := tup [width (geometry w),orientation (geometry w),index w,chooseField 0 w]
  have hPadInput : PolyTimeComputable padInput := by
    apply tuple_polytime [width ∘ geometry,orientation ∘ geometry,index,chooseField 0]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hWidth.comp hGeometry
    · exact hOrientation.comp hGeometry
    · exact hIndex
    · exact hChoose 0
  let args (w : Str) := tup [mode w,reply w,padInput w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [mode,reply,padInput]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hMode
    · exact hReply
    · exact hPadInput
  refine ⟨verify ∘ args,hVerify.comp hArgs,?_⟩
  intro jobs roster secrets depth v base ambient sourceRounds round plans keys j L i hLeaves π raw secret
    hRange hAt hSize hBank hSecret hKeys hSmall k n key updated
  let rosterCode := preparationJobsCode jobs
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let snapshot := tup [unary (7^v),perm,List.ofFn raw]
  let choices := tup [tup roster,tup (secrets.map fun b => [b])]
  let a : Fin 5 → Str := ![rosterCode,unary (4^depth),unary round,snapshot,choices]
  let w := tup (List.ofFn a)
  have hA (p : Fin 5) : field p w = a p := hF p a
  have hAddr : address w = tup [unary j.val,unary i.val] := by
    change select (tup [field 0 w,field 1 w,field 2 w]) = _
    rw [hA 0,hA 1,hA 2]
    have h := hs jobs depth round hRange
    change select (tup [preparationJobsCode jobs,unary (4^depth),unary round]) =
      tup [unary (fourDistillationRoundAddress jobs depth round).1,unary (fourDistillationRoundAddress jobs depth round).2] at h
    rw [hAt] at h
    exact h
  have hJob' : job w = unary j.val := (congrArg (pair 0) hAddr).trans (hP 0 ![unary j.val,unary i.val])
  have hNode' : node w = unary i.val := (congrArg (pair 1) hAddr).trans (hP 1 ![unary j.val,unary i.val])
  have hKind' : kind w = k.code := by
    change lookup (tup [job w,field 0 w]) = _
    rw [hJob',hA 0]
    change lookup (tup [unary j.val,tup (jobs.map PreparationTreeKind.code)]) = _
    rw [hl _ _ (by simpa only [List.length_map] using j.isLt),List.getElem_map]
    rfl
  have hPayload' (p : Fin 2) : payload p w = (![tup roster,tup (secrets.map fun b => [b])] : Fin 2 → Str) p :=
    (congrArg (pair p) (hA 4)).trans (hP p ![tup roster,tup (secrets.map fun b => [b])])
  have hBank' : chooseField 0 w = distillationKeyRecords (L.distillationBank keys) := by
    have hI : j.val < roster.length := hSize.symm ▸ j.isLt
    have he : roster[j.val] = distillationKeyRecords (L.distillationBank keys) :=
      (Option.some.inj ((List.getElem?_eq_getElem hI).symm.trans hBank)).trans (L.distillationBank_encode keys).symm
    change lookup (tup [job w,payload 0 w]) = _
    rw [hJob',show payload 0 w = tup roster from hPayload' 0,hl _ _ hI]
    exact he
  have hSecret' : chooseField 1 w = [secret] := by
    obtain ⟨hI,he⟩ := List.getElem?_eq_some_iff.mp hSecret
    change lookup (tup [job w,payload 1 w]) = _
    rw [hJob',show payload 1 w = tup (secrets.map fun b => [b]) from hPayload' 1,
      hl _ _ (by simpa only [List.length_map] using hI),List.getElem_map,he]
  have hMode' : mode w = k.code ++ [secret] := by
    change kind w ++ chooseField 1 w = _
    rw [hKind',hSecret']
  have hB' (p : Fin 3) : b p w = (![unary (7^v),perm,List.ofFn raw] : Fin 3 → Str) p :=
    (congrArg (common p) (hA 3)).trans (hC p ![unary (7^v),perm,List.ofFn raw])
  have hBlocks' : blocks w = unary k.logicalWires := by
    change common 0 (kindData (kind w)) = _
    rw [hKind',hk]
    exact hC 0 (fun p => unary (preparationKindData k p))
  have hReply' : reply w = tup [unary (7^v),unary k.logicalWires,perm,List.ofFn raw] := by
    change tup [b 0 w,blocks w,b 1 w,b 2 w] = _
    rw [hB' 0,hBlocks',hB' 1,hB' 2]
    rfl
  have hGeometry' : geometry w = tup [unary (7^v),k.code] := by
    change tup [b 0 w,kind w] = _
    rw [show b 0 w = unary (7^v) from hB' 0,hKind']
  have hIndex' : index w = input (fun q : Fin 4 => (n.childLeaf q).val) := by
    change lookup (tup [node w,nodeOrder (field 1 w)]) = _
    rw [hNode',hA 1,show a 1 = unary (4^depth) from rfl,hn,
      hl _ _ (by simpa only [List.length_map] using i.isLt),List.getElem_map]
    rfl
  have hPadInput' : padInput w = tup [unary (k.resourceRows v),tup (List.ofFn fun q => [k.distillationOrientation v q]),
      input (fun q : Fin 4 => (n.childLeaf q).val),distillationKeyRecords (L.distillationBank keys)] := by
    change tup [width (geometry w),orientation (geometry w),index w,chooseField 0 w] = _
    rw [hGeometry',hw,ho,hIndex',hBank']
  change verify (tup [mode w,reply w,padInput w]) = _
  rw [hMode',hReply',hPadInput']
  exact hv k n secret π raw (L.distillationBank keys)
    (by rw [L.distillationBank_length,hLeaves]) (L.distillationBank_enough keys hKeys) (L.distillationBank_digits keys hSmall)

end QSampVerif
