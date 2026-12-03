import Theorems.Lem_QSampVerif_ProtocolCCZRootSchedule
import Theorems.Lem_QSampVerif_ProtocolTargetRoundSchedule
import Theorems.Lem_QSampVerif_NativeDistillationReportAssembly

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout TriorthogonalCCZ Distillation

/-- Count the earlier target CCZ instructions to select the corresponding
tree from the original Section 10 root ledger. -/
def targetCCZRootOrdinal (lam : ℕ) (C : TargetCircuit) (i : ℕ) : ℕ :=
  (((compiledTargetWord lam C).take i).filter PhysicalEmitter.gateTag).length

private theorem cczRootJobIndices_append (before after : List PreparationTreeKind) :
    cczRootJobIndices (before++after) =
      cczRootJobIndices before ++ (cczRootJobIndices after).map (before.length+·) := by
  unfold cczRootJobIndices
  rw [List.length_append,List.range_add,List.filter_append,List.filter_map]
  congr 1
  · apply List.filter_congr
    intro j hj
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left (List.mem_range.mp hj)]
  · apply congrArg (List.map (before.length+·))
    apply List.filter_congr
    intro j _
    simp only [Function.comp_def,List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]

private theorem ccZGateJob_filter (nodes : ℕ) (tag : Bool) :
    (gatePreparationJobs nodes tag).filter (fun k => decide (k = .ccz)) =
      if tag then [.ccz] else [] := by
  cases tag
  · rfl
  · simp only [gatePreparationJobs,List.filter_append]
    have hTick : ∀ raw ∈ cczDistillationNodeJobs, (decide (raw = PreparationTreeKind.ccz)) = false := by decide
    have hAux : ((List.replicate nodes cczDistillationNodeJobs).flatten).filter (fun k => decide (k = .ccz)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro raw hr
      obtain ⟨job,hj,hMem⟩ := List.mem_flatten.mp hr
      have hj' := (List.mem_replicate.mp hj).2
      rw [hTick raw (hj' ▸ hMem)]
      decide
    rw [hAux]
    rfl

theorem preparationJobs_cczRootIndices_length (logical nodes : ℕ) (tags : Str) :
    (cczRootJobIndices (preparationJobs logical nodes tags)).length = (tags.filter id).length := by
  rw [cczRootJobIndices_length]
  unfold preparationJobs
  rw [List.filter_append,List.length_append]
  have hZeros : (List.replicate logical PreparationTreeKind.zero).filter (fun k => decide (k = .ccz)) = [] := by simp
  rw [hZeros,List.length_nil,Nat.zero_add]
  induction tags with
  | nil => rfl
  | cons tag tags ih =>
    rw [List.flatMap_cons,List.filter_append,List.length_append,ccZGateJob_filter,ih]
    cases tag <;> simp [Nat.add_comm]

private theorem cczRootJobIndices_head (nodes : ℕ) (after : List PreparationTreeKind) :
    (cczRootJobIndices (gatePreparationJobs nodes true++after))[0]? = some 0 := by
  let tail := cczEvaluationJobs.tail ++ (List.replicate nodes cczDistillationNodeJobs).flatten ++ after
  have h : gatePreparationJobs nodes true ++ after = .ccz :: tail := rfl
  rw [h]
  unfold cczRootJobIndices
  rw [List.length_cons,show tail.length+1 = 1+tail.length by omega,List.range_add,List.filter_append]
  rfl

/-- The original accepted CCZ ledger indexes exactly the resource
interval of the current compiled target instruction. -/
theorem targetCCZRootOrdinal_at (lam : ℕ) (C : TargetCircuit) (i : Fin (compiledTargetWord lam C).length)
    (operand : Fin 3 → Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .ccz (operand 0) (operand 1) (operand 2)) :
    (cczRootJobIndices (protocolPreparationJobs lam C))[targetCCZRootOrdinal lam C i.val]? =
      some (targetInstructionRosterBase lam C i.val) := by
  let μ := protocolScale lam C.encode.length
  let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let logical := ambientWidth C.n (targetTicketBits lam C)
  let word := compiledTargetWord lam C
  let nodes := cczDistillationNodes depth
  let tag := (PhysicalEmitter.gateTag : RealInstr logical → Bool)
  let realJobs := gatePreparationJobs nodes ∘ tag
  let before := List.replicate logical PreparationTreeKind.zero ++ (word.take i.val).flatMap realJobs
  let after := (word.drop (i.val+1)).flatMap realJobs
  have hWord : word = word.take i.val ++ word[i] :: word.drop (i.val+1) :=
    (List.take_append_drop i.val word).symm.trans
      (congrArg (word.take i.val ++ ·) (List.drop_eq_getElem_cons i.isLt))
  have hJobs : protocolPreparationJobs lam C = before ++ (gatePreparationJobs nodes true ++ after) := by
    change List.replicate logical PreparationTreeKind.zero ++ (word.map tag).flatMap (gatePreparationJobs nodes) = _
    rw [List.flatMap_map]
    have hFlat : word.flatMap realJobs = ((word.take i.val).flatMap realJobs) ++ (gatePreparationJobs nodes true ++ after) := by
      calc
        _ = (word.take i.val ++ word[i] :: word.drop (i.val+1)).flatMap realJobs := congrArg (List.flatMap realJobs) hWord
        _ = _ := by
          simp only [List.flatMap_append,List.flatMap_cons]
          have hHead : realJobs word[i] = gatePreparationJobs nodes true := congrArg realJobs hGate
          rw [hHead]
    change List.replicate logical PreparationTreeKind.zero ++ word.flatMap realJobs = _
    rw [hFlat]
    simp only [before,List.append_assoc]
  have hCount : (cczRootJobIndices before).length = targetCCZRootOrdinal lam C i.val := by
    have he : before = preparationJobs logical nodes ((word.take i.val).map tag) := by
      unfold before preparationJobs
      rw [List.flatMap_map]
      rfl
    rw [he,preparationJobs_cczRootIndices_length,List.filter_map,List.length_map]
    rfl
  have hLen : before.length = targetInstructionRosterBase lam C i.val := by
    simp only [before,List.length_append,List.length_replicate,targetInstructionRosterBase,word,logical,realJobs,tag,nodes,depth,μ]
  rw [hJobs,cczRootJobIndices_append,← hCount,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_map,
    cczRootJobIndices_head,Option.map_some,hLen,Nat.add_zero]

/-- Compile the root ordinal by counting earlier CCZ tags in the
same emitted H/CCZ word as the rest of the protocol. -/
theorem targetCCZRootOrdinal_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C i, i ≤ (compiledTargetWord lam C).length →
      f (tup [commonInput lam C,unary i]) = unary (targetCCZRootOrdinal lam C i) := by
  obtain ⟨compile,hCompile,hc⟩ := compiledTargetWord_polytime
  obtain ⟨tags,hTags,ht⟩ := PhysicalEmitter.gateTags_polytime
  obtain ⟨slice,hSlice,hs⟩ := rawBitSlice_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let row := tags ∘ compile ∘ pair 0
  have hRow : PolyTimeComputable row := hTags.comp (hCompile.comp (hPair 0))
  let cut (w : Str) := slice (tup [row w,zero w,pair 1 w])
  have hCut : PolyTimeComputable cut := by
    apply hSlice.comp
    apply tuple_polytime [row,zero,pair 1]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hRow
    · exact hZero
    · exact hPair 1
  let keep := StringTransducers.rewriteBits [] [] (fun b => if b then [true] else [])
  have hKeep : PolyTimeComputable keep := StringTransducers.rewriteBits_polytime ..
  refine ⟨keep ∘ cut,hKeep.comp hCut,?_⟩
  intro lam C i hi
  let x := commonInput lam C
  let w := tup [x,unary i]
  let word := compiledTargetWord lam C
  have hr : row w = word.map PhysicalEmitter.gateTag := by
    change tags (compile (pair 0 w)) = _
    rw [show pair 0 w = x from hP 0 ![x,unary i],show compile x = PhysicalEmitter.encodeWord word from hc lam C,ht]
  have hz : zero w = unary 0 := by simp [zero,StringTransducers.rewriteBits,unary]
  have hCut' : cut w = (word.take i).map PhysicalEmitter.gateTag := by
    change slice (tup [row w,zero w,pair 1 w]) = _
    rw [hr,hz,show pair 1 w = unary i from hP 1 ![x,unary i],hs _ _ _ (by simpa only [List.length_map,Nat.zero_add] using hi),
      List.drop_zero,← List.map_take]
  have hKeep' (l : List Bool) : keep l = unary (l.filter id).length := by
    induction l with
    | nil => rfl
    | cons b tail ih =>
      cases b <;> simp [keep,StringTransducers.rewriteBits,unary] at ih ⊢
      all_goals first | exact ih | exact congrArg (true :: ·) ih
  change keep (cut w) = _
  rw [hCut',hKeep',List.filter_map,List.length_map]
  rfl

end QSampVerif
