import Theorems.Lem_QSampVerif_ProtocolCCZClockRuntime
import Theorems.Lem_QSampVerif_ProtocolCCZChronologicalReplay

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3500

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

attribute [local irreducible] protocolScale protocolPreparationJobs

/-- Read the CCZ runtime context from the same accepted preparation
view, retaining the actual private permutation, ordering bits and roster. -/
theorem nativeCCZViewContext_polytime {frontContext : Str → Str} (hFront : PolyTimeComputable frontContext) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (roster : List Str) (perm order : Str),
        let x := commonInput lam C
        let μ := protocolScale lam C.encode.length
        let v := Nat.clog 3 (μ^3)
        let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
        let jobs := protocolPreparationJobs lam C
        let w := V.view x tape tr
        frontContext w = tup [preparationJobsCode jobs,unary (4^depth),unary (7^v),tup roster,perm,order] →
        f w = cczClockReplayContext depth v jobs roster perm order := by
  obtain ⟨header,hHeader,hh⟩ := protocolPreparationTapeHeader_polytime
  obtain ⟨common,hCommon,hc⟩ := tupField_polytime (0 : Fin 3)
  obtain ⟨leaves,hLeaves,hl⟩ := tupField_polytime (3 : Fin 4)
  obtain ⟨width,hWidth,hw⟩ := mul (constant 3) (argument (0 : Fin 1))
  choose field hField hF using (fun j : Fin 6 => tupField_polytime j)
  let prior (j : Fin 6) := field j ∘ frontContext
  have hPrior (j : Fin 6) : PolyTimeComputable (prior j) := (hField j).comp hFront
  let fourteen := leaves ∘ header ∘ common
  have hFourteen : PolyTimeComputable fourteen := hLeaves.comp (hHeader.comp hCommon)
  let physical := width ∘ selfDelim ∘ prior 2
  have hPhysical : PolyTimeComputable physical := hWidth.comp (StringTransducers.selfDelim_polytime.comp (hPrior 2))
  let fs := [prior 1,fourteen,physical,prior 0,prior 3,prior 2,prior 4,prior 5]
  refine ⟨fun w => tup (fs.map fun f => f w),tuple_polytime fs ?_,?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hPrior _ | exact hFourteen | exact hPhysical
  intro V lam C tape tr roster perm order x μ v depth jobs w hFrontAt
  let a : Fin 6 → Str := ![preparationJobsCode jobs,unary (4^depth),unary (7^v),tup roster,perm,order]
  let log := tup (tr.flatMap fun a => [a.1.take (V.msgBound x),a.2.take (V.msgBound x)])
  let bits := HNTest.NativeMeasurement.protocolCoinPrecision μ
  have hA (j : Fin 6) : prior j w = a j := (congrArg (field j) hFrontAt).trans (hF j a)
  have hX : common w = x := hc ![x,tape,log]
  have h14 : fourteen w = unary (14^depth) := by
    change leaves (header (common w)) = _
    rw [hX,show header x = preparationTapeHeader μ from hh lam C]
    exact hl ![unary (7^v),unary bits,unary (4^depth),unary (14^depth)]
  have hW : physical w = unary (3*7^v) := by
    change width (selfDelim (prior 2 w)) = _
    rw [show prior 2 w = unary (7^v) from hA 2]
    have hIn : selfDelim (unary (7^v)) = input (![7^v] : Fin 1 → ℕ) := by simp [input,tup]
    rw [hIn]
    exact hw ![7^v]
  change tup [prior 1 w,fourteen w,physical w,prior 0 w,prior 3 w,prior 2 w,prior 4 w,prior 5 w] = _
  rw [hA,h14,hW,hA,hA,hA,hA,hA]
  rfl

/-- Build the seed and fixed replay capacity from the original public
width and number of scheduled native nodes. -/
theorem nativeCCZViewReplaySeed_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ depth v ambient (jobs : List PreparationTreeKind) (roster : List Str) (perm order : Str),
      let total := (cczRootJobIndices jobs).length*cczDistillationNodes depth
      let room := nativeCCZReplayCapacity ambient total (3*7^v)
      let ctx := cczClockReplayContext depth v jobs roster perm order
      f (tup [unary ambient,ctx]) = tup [cczReplaySeed room ambient total,cczReplayContext room false ctx] := by
  obtain ⟨horizon,hHorizon,hh⟩ := nativeCCZClockHorizon_polytime
  obtain ⟨nodes,hNodes,hn⟩ := UnaryVariableDivision.div (argument (0 : Fin 1)) (constant cczDistillationNodeRounds)
  obtain ⟨initial,hInitial,hi⟩ := nativeCCZInitialState_polytime
  obtain ⟨capacity,hCapacity,hc⟩ := nativeCCZReplayCapacity_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨width,hWidth,hw⟩ := tupField_polytime (2 : Fin 8)
  let total := nodes ∘ selfDelim ∘ horizon ∘ pair 1
  have hTotal : PolyTimeComputable total := hNodes.comp (StringTransducers.selfDelim_polytime.comp (hHorizon.comp (hPair 1)))
  let room (w : Str) := capacity (tup [pair 0 w,total w,width (pair 1 w)])
  have hRoom : PolyTimeComputable room := by
    apply hCapacity.comp
    apply tuple_polytime [pair 0,total,width ∘ pair 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hPair 0
    · exact hTotal
    · exact hWidth.comp (hPair 1)
  let start (w : Str) := initial (tup [pair 0 w,total w])
  have hStart : PolyTimeComputable start := hInitial.comp ((hPair 0).tup2 hTotal)
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  let one := StringTransducers.rewriteBits [true] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  have hOne : PolyTimeComputable one := StringTransducers.rewriteBits_polytime ..
  let seedContext (w : Str) := tup [one w,start w,room w]
  let liveContext (w : Str) := tup [zero w,pair 1 w,room w]
  have hSeedContext : PolyTimeComputable seedContext := by
    apply tuple_polytime [one,start,room]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hOne
    · exact hStart
    · exact hRoom
  have hLiveContext : PolyTimeComputable liveContext := by
    apply tuple_polytime [zero,pair 1,room]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hZero
    · exact hPair 1
    · exact hRoom
  let seed (w : Str) := tup [seedContext w,zero w,zero w]
  have hSeed : PolyTimeComputable seed := by
    apply tuple_polytime [seedContext,zero,zero]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hSeedContext
    · exact hZero
    · exact hZero
  refine ⟨fun w => tup [seed w,liveContext w],hSeed.tup2 hLiveContext,?_⟩
  intro depth v ambient jobs roster perm order n cap ctx
  let w := tup [unary ambient,ctx]
  have h0 : pair 0 w = unary ambient := hP 0 ![unary ambient,ctx]
  have h1 : pair 1 w = ctx := hP 1 ![unary ambient,ctx]
  have hW : width (pair 1 w) = unary (3*7^v) := by
    rw [h1]
    exact hw ![unary (4^depth),unary (14^depth),unary (3*7^v),preparationJobsCode jobs,tup roster,unary (7^v),perm,order]
  have hN : total w = unary n := by
    change nodes (selfDelim (horizon (pair 1 w))) = _
    have hH : horizon (pair 1 w) = unary (n*cczDistillationNodeRounds) := h1 ▸ hh depth v jobs roster perm order
    rw [hH]
    have hIn : selfDelim (unary (n*cczDistillationNodeRounds)) = input (![n*cczDistillationNodeRounds] : Fin 1 → ℕ) := by simp [input,tup]
    rw [hIn,hn]
    change unary (n*cczDistillationNodeRounds/cczDistillationNodeRounds) = unary n
    rw [Nat.mul_div_cancel _ (by decide)]
  have hRoom' : room w = unary cap := by
    change capacity (tup [pair 0 w,total w,width (pair 1 w)]) = _
    rw [h0,hN,hW]
    exact hc ambient n (3*7^v)
  have hStart' : start w = (NativeCCZVerifierState.initial ambient n).code := by
    change initial (tup [pair 0 w,total w]) = _
    rw [h0,hN]
    exact hi ambient n
  have hZ : zero w = [] := by simp [zero,StringTransducers.rewriteBits]
  have hO : one w = [true] := by simp [one,StringTransducers.rewriteBits]
  change tup [tup [tup [one w,start w,room w],zero w,zero w],tup [zero w,pair 1 w,room w]] = _
  rw [hZ,hO,hStart',hRoom',h1]
  rfl

end QSampVerif.TriorthogonalCCZ
