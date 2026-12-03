import Theorems.Lem_QSampVerif_ProtocolDistillationOrderTable
import Theorems.Lem_QSampVerif_ProtocolAuthenticatedHandoff

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationRunTapes

/-- Compile the public dimensions and private row tables from the original
preparation input. The last two fields of the output are used only by
the verifier. -/
theorem protocolFourDistillationContext_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C first (tape perm : Str) (roster : List Str),
      let μ := protocolScale lam C.encode.length
      let v := Nat.clog 3 (μ^3)
      let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
      f (tup [tup [commonInput lam C,unary first,tape],tup [perm,tup roster]]) =
        tup [preparationJobsCode (protocolPreparationJobs lam C),unary (4^depth),unary (7^v),tup roster,
          perm,tup ((protocolDistillationOrderTable lam C first tape).map fun b => [b])] := by
  obtain ⟨jobs,hJobs,hj⟩ := protocolPreparationJobs_polytime
  obtain ⟨header,hHeader,hh⟩ := protocolPreparationTapeHeader_polytime
  obtain ⟨order,hOrder,ho⟩ := protocolDistillationOrderTable_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨common,hCommon,hc⟩ := tupField_polytime (0 : Fin 3)
  choose dim hDim hD using (fun j : Fin 4 => tupField_polytime j)
  let input := common ∘ pair 0
  have hInput : PolyTimeComputable input := hCommon.comp (hPair 0)
  let fields := [jobs ∘ input,dim 2 ∘ header ∘ input,dim 0 ∘ header ∘ input,
    pair 1 ∘ pair 1,pair 0 ∘ pair 1,order ∘ pair 0]
  refine ⟨fun w => tup (fields.map fun f => f w),tuple_polytime fields ?_,?_⟩
  · intro f hf
    simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hJobs.comp hInput
    · exact (hDim 2).comp (hHeader.comp hInput)
    · exact (hDim 0).comp (hHeader.comp hInput)
    · exact (hPair 1).comp (hPair 1)
    · exact (hPair 0).comp (hPair 1)
    · exact hOrder.comp (hPair 0)
  intro lam C first tape perm roster μ v depth
  let x := commonInput lam C
  let c := tup [x,unary first,tape]
  let privateBank := tup [perm,tup roster]
  let w := tup [c,privateBank]
  have h0 : pair 0 w = c := hP 0 ![c,privateBank]
  have h1 : pair 1 w = privateBank := hP 1 ![c,privateBank]
  have hX : input w = x := (congrArg common h0).trans (hc ![x,unary first,tape])
  have hJobs' : jobs (input w) = preparationJobsCode (protocolPreparationJobs lam C) :=
    (congrArg jobs hX).trans (hj lam C)
  have hHeader' : header (input w) = preparationTapeHeader μ :=
    (congrArg header hX).trans (hh lam C)
  let bits := HNTest.NativeMeasurement.protocolCoinPrecision μ
  have hDepth : dim 2 (preparationTapeHeader μ) = unary (4^depth) :=
    hD 2 ![unary (7^v),unary bits,unary (4^depth),unary (14^depth)]
  have hV : dim 0 (preparationTapeHeader μ) = unary (7^v) :=
    hD 0 ![unary (7^v),unary bits,unary (4^depth),unary (14^depth)]
  have hOrd : order c = tup ((protocolDistillationOrderTable lam C first tape).map fun b => [b]) :=
    ho lam C first tape
  change tup [jobs (input w),dim 2 (header (input w)),dim 0 (header (input w)),pair 1 (pair 1 w),
    pair 0 (pair 1 w),order (pair 0 w)] = _
  rw [hJobs',hHeader',hDepth,hV,h0,h1,show pair 1 privateBank = tup roster from hP 1 ![perm,tup roster],
    show pair 0 privateBank = perm from hP 0 ![perm,tup roster],hOrd]

/-- Obtain the four-ary verifier context directly from the original
clipped view and the already accepted preparation handoff. -/
theorem protocolFourDistillationContextFromView_polytime {offset bank : Str → Str}
    (hOffset : PolyTimeComputable offset) (hBank : PolyTimeComputable bank) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) lam C (tape perm : Str) (tr : List (Str × Str)) (roster : List Str),
        let x := commonInput lam C
        let μ := protocolScale lam C.encode.length
        let v := Nat.clog 3 (μ^3)
        let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
        let first := (offset x).length
        let w := V.view x tape tr
        offset x = unary first →
        bank w = tup [perm,tup roster] →
        f w = tup [preparationJobsCode (protocolPreparationJobs lam C),unary (4^depth),unary (7^v),
          tup roster,perm,tup ((protocolDistillationOrderTable lam C first tape).map fun b => [b])] := by
  obtain ⟨context,hContext,hc⟩ := protocolFourDistillationContext_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let original (w : Str) := tup [field 0 w,offset (field 0 w),field 1 w]
  have hOriginal : PolyTimeComputable original := by
    apply tuple_polytime [field 0,offset ∘ field 0,field 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 0
    · exact hOffset.comp (hField 0)
    · exact hField 1
  refine ⟨fun w => context (tup [original w,bank w]),hContext.comp (hOriginal.tup2 hBank),?_⟩
  intro V lam C tape perm tr roster x μ v depth first w hFirst hBank'
  let log := tup (tr.flatMap fun row => [row.1.take (V.msgBound x),row.2.take (V.msgBound x)])
  have h0 : field 0 w = x := hF 0 ![x,tape,log]
  have h1 : field 1 w = tape := hF 1 ![x,tape,log]
  change context (tup [tup [field 0 w,offset (field 0 w),field 1 w],bank w]) = _
  rw [h0,h1,hFirst,hBank']
  exact hc lam C first tape perm roster

end QSampVerif
