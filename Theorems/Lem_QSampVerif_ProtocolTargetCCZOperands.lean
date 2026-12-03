import Theorems.Lem_QSampVerif_ProtocolTargetNativeSchedule

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout Distillation

/-- The operand order is the order of the original compiled instruction. -/
def PhysicalEmitter.operands {n : ℕ} : RealInstr n → List (Fin n)
  | .h i => [i]
  | .ccz i j k => [i,j,k]

/-- Remove a one-bit prefix while preserving every subsequent bit. -/
theorem dropLeadingBit_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (tag : Bool) (w : Str), f (tag::w) = w := by
  obtain ⟨slice,hSlice,hs⟩ := rawBitSlice_polytime
  obtain ⟨subtract,hSubtract,hsub⟩ := sub (argument (0 : Fin 1)) (constant 1)
  let length (w : Str) := subtract (selfDelim (unary w.length))
  have hLength : PolyTimeComputable length := hSubtract.comp
    (StringTransducers.selfDelim_polytime.comp unaryLength_polytime)
  let one := StringTransducers.rewriteBits [true] [] (fun _ => [])
  have hOne : PolyTimeComputable one := StringTransducers.rewriteBits_polytime ..
  have hIdEq : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
    funext w
    simp [StringTransducers.rewriteBits,List.flatMap_singleton']
  have hId : PolyTimeComputable (id : Str → Str) := hIdEq ▸ StringTransducers.rewriteBits_polytime ..
  let args (w : Str) := tup [w,one w,length w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [id,one,length]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hId
    · exact hOne
    · exact hLength
  refine ⟨slice ∘ args,hSlice.comp hArgs,?_⟩
  intro tag w
  have ho : one (tag::w) = unary 1 := by simp [one,StringTransducers.rewriteBits,unary]
  have hLen : length (tag::w) = unary w.length := by
    change subtract (selfDelim (unary (w.length+1))) = _
    have hx : selfDelim (unary (w.length+1)) = UnaryTupleArithmetic.input (![w.length+1] : Fin 1 → ℕ) := by
      simp [UnaryTupleArithmetic.input,tup]
    rw [hx,hsub]
    rfl
  change slice (tup [tag::w,one (tag::w),length (tag::w)]) = _
  rw [ho,hLen,hs _ 1 _ (by simp [Nat.add_comm]),List.drop_succ_cons,List.drop_zero,List.take_length]

/-- Reframe the literal operand bytes of a compiled instruction as a list
of publicly addressed target wires. -/
theorem PhysicalEmitter.gateOperands_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n : ℕ} (g : RealInstr n), f (PhysicalEmitter.encodeGate g) = wireList (PhysicalEmitter.operands g) := by
  obtain ⟨tail,hTail,ht⟩ := dropLeadingBit_polytime
  let reframe := StringTransducers.rewriteBits [] [] (fun b => if b then [true,true] else [false])
  have hReframe : PolyTimeComputable reframe := StringTransducers.rewriteBits_polytime ..
  refine ⟨reframe ∘ tail,hReframe.comp hTail,?_⟩
  let emit (b : Bool) : Str := if b then [true,true] else [false]
  have hUnit (j : ℕ) : (encNat j).flatMap emit = selfDelim (unary j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change (true :: encNat j).flatMap emit = selfDelim (true :: unary j)
      rw [List.flatMap_cons,ih]
      rfl
  intro n g
  cases g with
  | h i =>
    change reframe (tail (false :: encNat i.val)) = _
    rw [ht]
    simpa only [reframe,StringTransducers.rewriteBits,List.nil_append,List.append_nil,operands,wireList,
      List.map_cons,List.map_nil,tup,List.flatMap_cons,List.flatMap_nil] using hUnit i.val
  | ccz i j k =>
    change reframe (tail (true :: (encNat i.val ++ encNat j.val ++ encNat k.val))) = _
    rw [ht]
    simp only [reframe,StringTransducers.rewriteBits,List.nil_append,List.append_nil,operands]
    change (encNat i.val ++ encNat j.val ++ encNat k.val).flatMap emit = wireList [i,j,k]
    rw [List.flatMap_append,List.flatMap_append,hUnit,hUnit,hUnit]
    simp [wireList,tup,List.append_assoc]

/-- Obtain the actual wire ordinals and the opening absolute resource
address for a literal gate of the compiled target. -/
theorem targetInstructionOperands_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C (i : Fin (compiledTargetWord lam C).length),
      f (tup [commonInput lam C,unary i.val]) =
        tup [wireList (PhysicalEmitter.operands ((compiledTargetWord lam C)[i])),
          unary (targetInstructionRosterBase lam C i.val)] := by
  obtain ⟨compile,hCompile,hc⟩ := compiledTargetWord_polytime
  obtain ⟨records,hRecords,hr⟩ := PhysicalEmitter.gateRecords_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨base,hBase,hb⟩ := targetInstructionRosterBase_polytime
  obtain ⟨operands,hOperands,ho⟩ := PhysicalEmitter.gateOperands_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let fetch (w : Str) := lookup (tup [pair 1 w,records (compile (pair 0 w))])
  have hFetch : PolyTimeComputable fetch := hLookup.comp ((hPair 1).tup2 (hRecords.comp (hCompile.comp (hPair 0))))
  refine ⟨fun w => tup [operands (fetch w),base w],(hOperands.comp hFetch).tup2 hBase,?_⟩
  intro lam C i
  let x := commonInput lam C
  let word := compiledTargetWord lam C
  let w := tup [x,unary i.val]
  have hFetch' : fetch w = PhysicalEmitter.encodeGate word[i] := by
    change lookup (tup [pair 1 w,records (compile (pair 0 w))]) = _
    rw [show pair 0 w = x from hP 0 ![x,unary i.val],show pair 1 w = unary i.val from hP 1 ![x,unary i.val],
      show compile x = PhysicalEmitter.encodeWord word from hc lam C,hr,
      hl _ _ (by simpa only [List.length_map,word] using i.isLt),List.getElem_map]
    rfl
  change tup [operands (fetch w),base w] = _
  rw [hFetch',ho,hb lam C i.val i.isLt.le]

end QSampVerif
