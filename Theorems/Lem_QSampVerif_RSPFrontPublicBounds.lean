import Theorems.Lem_QSampVerif_RSPPublicFrontGeometry

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The source and MBQC front has a public round count and a public
random-tape prefix length. Private shuffle and selection coins can be
allocated after the source, key, and mask prefix. -/
theorem rspFrontPublicBounds_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ depth bits cap : ℕ) (plans : List MBQCCopyPlan) (code : Str),
        let ds := plans.map MBQCCopyPlan.dimensions
        let p := rspSetupFromModes C₀ d κ depth bits cap (rspCopyModes (plans.map MBQCCopyPlan.shape)) code
        let N := rspAttemptCount p.calibration p.modes.length p.defect
        let srcBits := N * rspAttemptCoinWidth S p.security p.depth p.bits
        f (tup [unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,tup (ds.map MBQCDimensions.code),code]) =
          tup [unary (2*N+1+mbqcPlanEdgeRounds plans+(ds.map MBQCDimensions.terminalRounds).sum),
            unary (srcBits+4*mbqcPlanVertices plans+mbqcPlanVertices plans),unary cap] := by
  obtain ⟨setup,hSetup,hs⟩ := rspSetupFromPublicGeometry_polytime
  obtain ⟨lengths,hLengths,hl⟩ := rspPrivatePlanSourceLengths_polytime hS
  obtain ⟨totals,hTotals,ht⟩ := mbqcCopyTotals_polytime
  choose field hField hF using (fun i : Fin 8 => tupField_polytime i)
  choose first hFirst hP using (fun i : Fin 2 => tupField_polytime i)
  choose last hLast hL using (fun i : Fin 4 => tupField_polytime i)
  let source (i : Fin 2) := first i ∘ lengths ∘ setup
  have hSource (i : Fin 2) : PolyTimeComputable (source i) := (hFirst i).comp (hLengths.comp hSetup)
  let copies (i : Fin 4) := last i ∘ totals ∘ field 6
  have hCopies (i : Fin 4) : PolyTimeComputable (copies i) := (hLast i).comp (hTotals.comp (hField 6))
  let totalRounds (w : Str) := source 0 w ++ copies 1 w ++ copies 2 w
  have hRounds : PolyTimeComputable totalRounds := ((hSource 0).append (hCopies 1)).append (hCopies 2)
  let four := StringTransducers.rewriteBits [] [] (fun _ => unary 4)
  have hFour : PolyTimeComputable four := StringTransducers.rewriteBits_polytime ..
  let totalCoins (w : Str) := source 1 w ++ four (copies 0 w) ++ copies 0 w
  have hCoins : PolyTimeComputable totalCoins :=
    ((hSource 1).append (hFour.comp (hCopies 0))).append (hCopies 0)
  let f (w : Str) := tup [totalRounds w,totalCoins w,field 5 w]
  have hf : PolyTimeComputable f := by
    apply tuple_polytime [totalRounds,totalCoins,field 5]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hRounds
    · exact hCoins
    · exact hField 5
  refine ⟨f,hf,?_⟩
  intro C₀ d κ depth bits cap plans code ds p N srcBits
  let publicSetup := rspSetupFromPublicGeometry C₀ d κ depth bits cap ds code
  let a : Fin 8 → Str := ![unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,tup (ds.map MBQCDimensions.code),code]
  let w := tup (List.ofFn a)
  have hA (j : Fin 8) : field j w = a j := hF j a
  have hSet : setup w = publicSetup.encode := hs C₀ d κ depth bits cap ds code
  have hEqualLength : publicSetup.modes.length = p.modes.length := by
    have h := (rspSetupFromPublicGeometry_sameSizes C₀ d κ depth bits cap plans code).2
    exact congrFun h 1
  have hLen : lengths (setup w) = tup [unary (2*N+1),unary srcBits] := by
    rw [hSet,hl publicSetup,hEqualLength]
    rfl
  have hSrc (j : Fin 2) : source j w = (![unary (2*N+1),unary srcBits] : Fin 2 → Str) j := by
    change first j (lengths (setup w)) = _
    rw [hLen]
    exact hP j ![unary (2*N+1),unary srcBits]
  let counts : Fin 4 → Str := ![unary (mbqcPlanVertices plans),unary (mbqcPlanEdgeRounds plans),
    unary ((ds.map MBQCDimensions.terminalRounds).sum),unary ((ds.map MBQCDimensions.coreWidth).sum)]
  have hCounts (j : Fin 4) : copies j w = counts j := by
    change last j (totals (field 6 w)) = _
    rw [show field 6 w = tup (ds.map MBQCDimensions.code) from hA 6,ht ds]
    exact hL j counts
  have hFourEq (m : ℕ) : four (unary m) = unary (4*m) := by
    simp only [four,StringTransducers.rewriteBits,unary,List.nil_append,List.append_nil]
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show List.replicate (m+1) true = true :: List.replicate m true from List.replicate_succ,
        List.flatMap_cons,ih]
      change List.replicate 4 true ++ List.replicate (4*m) true = _
      rw [← List.replicate_add,Nat.mul_succ,Nat.add_comm]
  have hJoin (a b : ℕ) : unary a ++ unary b = unary (a+b) := (List.replicate_add a b true).symm
  change f w = _
  dsimp only [f,totalRounds,totalCoins]
  rw [show source 0 w = unary (2*N+1) from hSrc 0,show source 1 w = unary srcBits from hSrc 1,
    show copies 0 w = unary (mbqcPlanVertices plans) from hCounts 0,show copies 1 w = unary (mbqcPlanEdgeRounds plans) from hCounts 1,
    show copies 2 w = unary ((ds.map MBQCDimensions.terminalRounds).sum) from hCounts 2,hFourEq,show field 5 w = unary cap from hA 5]
  simp only [hJoin]

end QSampVerif.HNTest
