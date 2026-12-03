import Theorems.Lem_QSampVerif_ProtocolTargetNativeReadouts
import Theorems.Lem_QSampVerif_PhysicalGateRecords
import Theorems.Lem_QSampVerif_NativeDistillationReportAssembly
import Theorems.Lem_QSampVerif_ProtocolPreparationCoinWidths

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic
open Distillation RealCompilerLayout

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetWord

private theorem countGateBit_polytime (tag : Bool) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ w : Str, f w = unary (w.count tag) := by
  let emit (b : Bool) : Str := if b = tag then [true] else []
  let f := StringTransducers.rewriteBits [] [] emit
  refine ⟨f,StringTransducers.rewriteBits_polytime ..,?_⟩
  intro w
  simp only [f,StringTransducers.rewriteBits,List.nil_append,List.append_nil]
  induction w with
  | nil => rfl
  | cons b tail ih =>
    rw [List.flatMap_cons,ih,List.count_cons]
    by_cases h : b = tag
    · simp [emit,h,unary,List.replicate_succ]
    · simp [emit,h]

private theorem gatePreparationJobs_prefix_length (nodes : ℕ) (tags : Str) :
    (tags.flatMap (gatePreparationJobs nodes)).length = tags.count false + tags.count true*(14+271*nodes) := by
  induction tags with
  | nil => simp
  | cons b rest ih =>
    have hh : (gatePreparationJobs nodes false).length = 1 := rfl
    have hc : (gatePreparationJobs nodes true).length = 14+271*nodes := by
      have hNode : cczDistillationNodeJobs.length = 271 := by
        simp only [cczDistillationNodeJobs,List.length_append,List.length_replicate]
      have hEval : cczEvaluationJobs.length = 14 := by
        simp only [cczEvaluationJobs,List.length_append,List.length_replicate,List.length_singleton]
      have hRepeated (m : ℕ) : (List.replicate m cczDistillationNodeJobs).flatten.length = 271*m := by
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [List.replicate_succ,List.flatten_cons,List.length_append,hNode,ih]
          omega
      rw [gatePreparationJobs,List.length_append,hEval,hRepeated]
    rw [List.flatMap_cons,List.length_append,ih,List.count_cons,List.count_cons]
    cases b <;> simp [hh,hc,Nat.add_mul] <;> omega

/-- Compute a job's absolute original roster address from the literal
compiled word and the public number of auxiliary nodes per CCZ. -/
theorem targetInstructionRosterBase_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C i, i ≤ (compiledTargetWord lam C).length →
      f (tup [commonInput lam C,unary i]) = unary (targetInstructionRosterBase lam C i) := by
  obtain ⟨compile,hCompile,hc⟩ := compiledTargetWord_polytime
  obtain ⟨target,hTarget,hT⟩ := compiledTargetCircuit_polytime
  obtain ⟨tags,hTags,hTag⟩ := PhysicalEmitter.gateTags_polytime
  obtain ⟨header,hHeader,hh⟩ := protocolPreparationTapeHeader_polytime
  obtain ⟨fourteen,hFourteen,hF⟩ := tupField_polytime (3 : Fin 4)
  obtain ⟨width,hWidth,hW⟩ := tupField_polytime (0 : Fin 3)
  obtain ⟨nNodes,hNodes,hN⟩ := UnaryVariableDivision.div
    (sub (argument (0 : Fin 1)) (constant 1)) (constant 13)
  obtain ⟨take,hTake,ht⟩ := rawBitSlice_polytime
  obtain ⟨nH,hNH,hH⟩ := countGateBit_polytime false
  obtain ⟨nC,hNC,hC⟩ := countGateBit_polytime true
  obtain ⟨addJobs,hAdd,hA⟩ := add (add (argument (0 : Fin 4)) (argument 1))
    (mul (argument 2) (add (constant 14) (mul (constant 271) (argument 3))))
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let compiledTags := tags ∘ compile ∘ pair 0
  have hCompiledTags : PolyTimeComputable compiledTags := hTags.comp (hCompile.comp (hPair 0))
  let tagPrefix (w : Str) := take (tup [compiledTags w,zero w,pair 1 w])
  have hPrefix : PolyTimeComputable tagPrefix := by
    apply hTake.comp
    apply tuple_polytime [compiledTags,zero,pair 1]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hCompiledTags
    · exact hZero
    · exact hPair 1
  let nodes := nNodes ∘ selfDelim ∘ fourteen ∘ header ∘ pair 0
  have hNodeCount : PolyTimeComputable nodes := hNodes.comp
    (StringTransducers.selfDelim_polytime.comp (hFourteen.comp (hHeader.comp (hPair 0))))
  let data := width ∘ target ∘ pair 0
  have hData : PolyTimeComputable data := hWidth.comp (hTarget.comp (hPair 0))
  let args (w : Str) := tup [data w,nH (tagPrefix w),nC (tagPrefix w),nodes w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [data,nH ∘ tagPrefix,nC ∘ tagPrefix,nodes]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hData
    · exact hNH.comp hPrefix
    · exact hNC.comp hPrefix
    · exact hNodeCount
  refine ⟨addJobs ∘ args,hAdd.comp hArgs,?_⟩
  intro lam C i hi
  let x := commonInput lam C
  let w := tup [x,unary i]
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let bits := HNTest.NativeMeasurement.protocolCoinPrecision μ
  let n := ambientWidth C.n (targetTicketBits lam C)
  let word := compiledTargetWord lam C
  let tagsBefore := (word.map PhysicalEmitter.gateTag).take i
  have h0 : pair 0 w = x := hP 0 ![x,unary i]
  have h1 : pair 1 w = unary i := hP 1 ![x,unary i]
  have hData' : data w = unary n := by
    change width (target (pair 0 w)) = _
    rw [h0,show target x = (compiledTargetCircuit lam C).encode from hT lam C]
    exact hW ![unary n,encCirc (compiledTargetCircuit lam C).circ,wireList (compiledTargetCircuit lam C).outW]
  have hPrefix' : tagPrefix w = tagsBefore := by
    have hTags' : compiledTags w = word.map PhysicalEmitter.gateTag := by
      change tags (compile (pair 0 w)) = _
      rw [h0,show compile x = PhysicalEmitter.encodeWord word from hc lam C,hTag]
    have hz : zero w = unary 0 := by simp [zero,StringTransducers.rewriteBits,unary]
    change take (tup [compiledTags w,zero w,pair 1 w]) = _
    rw [hTags',hz,h1,ht _ 0 i (by simpa only [Nat.zero_add,List.length_map,word] using hi),List.drop_zero]
  have hNodes' : nodes w = unary (cczDistillationNodes depth) := by
    change nNodes (selfDelim (fourteen (header (pair 0 w)))) = _
    rw [h0,show header x = preparationTapeHeader μ from hh lam C,
      show fourteen (preparationTapeHeader μ) = unary (14^depth) from
        hF ![unary (7^v),unary bits,unary (4^depth),unary (14^depth)]]
    have hIn : selfDelim (unary (14^depth)) = input (![14^depth] : Fin 1 → ℕ) := by simp [input,tup]
    rw [hIn,hN]
    rfl
  change addJobs (tup [data w,nH (tagPrefix w),nC (tagPrefix w),nodes w]) = _
  rw [hData',hPrefix',hH,hC,hNodes']
  change addJobs (input ![n,tagsBefore.count false,tagsBefore.count true,cczDistillationNodes depth]) = _
  rw [hA]
  change unary (n+(tagsBefore.count false)+tagsBefore.count true*(14+271*cczDistillationNodes depth)) =
    unary (targetInstructionRosterBase lam C i)
  congr 1
  rw [Nat.add_assoc,← gatePreparationJobs_prefix_length]
  simp only [targetInstructionRosterBase,tagsBefore,← List.map_take,List.flatMap_map,Function.comp_def,n,word,μ,depth]

/-- Select the wire and its H resource from the same original compiled
instruction. The emitted pair feeds the public Bell program and live table. -/
theorem targetHadamardSchedule_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C (i : Fin (compiledTargetWord lam C).length)
      (wire : Fin (ambientWidth C.n (targetTicketBits lam C))),
      (compiledTargetWord lam C)[i] = .h wire →
      f (tup [commonInput lam C,unary i.val]) =
        tup [unary wire.val,unary (targetInstructionRosterBase lam C i.val)] := by
  obtain ⟨compile,hCompile,hc⟩ := compiledTargetWord_polytime
  obtain ⟨records,hRecords,hr⟩ := PhysicalEmitter.gateRecords_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨base,hBase,hb⟩ := targetInstructionRosterBase_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let fetch (w : Str) := lookup (tup [pair 1 w,records (compile (pair 0 w))])
  have hFetch : PolyTimeComputable fetch := hLookup.comp ((hPair 1).tup2 (hRecords.comp (hCompile.comp (hPair 0))))
  let operand := StringTransducers.rewriteBits [] [] (fun b => if b then [true] else [])
  have hOperand : PolyTimeComputable operand := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => tup [operand (fetch w),base w],(hOperand.comp hFetch).tup2 hBase,?_⟩
  intro lam C i wire hi
  let x := commonInput lam C
  let word := compiledTargetWord lam C
  let w := tup [x,unary i.val]
  have hFetch' : fetch w = PhysicalEmitter.encodeGate (.h wire) := by
    change lookup (tup [pair 1 w,records (compile (pair 0 w))]) = _
    rw [show pair 0 w = x from hP 0 ![x,unary i.val],show pair 1 w = unary i.val from hP 1 ![x,unary i.val],
      show compile x = PhysicalEmitter.encodeWord word from hc lam C,hr,
      hl _ _ (by simpa only [List.length_map,word] using i.isLt),List.getElem_map]
    exact congrArg PhysicalEmitter.encodeGate hi
  have hWire : operand (PhysicalEmitter.encodeGate (.h wire)) = unary wire.val := by
    simp only [operand,PhysicalEmitter.encodeGate,encNat,unary,StringTransducers.rewriteBits,List.flatMap_cons,
      List.flatMap_append,List.flatMap_nil,Bool.false_eq_true,if_false,List.nil_append,List.append_nil]
    generalize wire.val = m
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ,ih]
  change tup [operand (fetch w),base w] = _
  rw [hFetch',hWire,hb lam C i.val i.isLt.le]

/-- Extract the ordered logical operands of the terminal Z reads in uniform
polynomial time from the original target input. -/
theorem targetTerminalWires_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C, f (commonInput lam C) = wireList (targetTerminalWires lam C) := by
  obtain ⟨compile,hCompile,hc⟩ := compiledTargetCircuit_polytime
  obtain ⟨out,hOut,ho⟩ := tupField_polytime (2 : Fin 3)
  refine ⟨out ∘ compile,hOut.comp hCompile,?_⟩
  intro lam C
  change out (compile (commonInput lam C)) = _
  rw [hc]
  exact ho ![unary (compiledTargetCircuit lam C).n,encCirc (compiledTargetCircuit lam C).circ,
    wireList (compiledTargetCircuit lam C).outW]

end QSampVerif
