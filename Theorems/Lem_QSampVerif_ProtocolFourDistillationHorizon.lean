import Theorems.Lem_QSampVerif_ProtocolPreparationCoinWidths
import Theorems.Lem_QSampVerif_NativeDistillationTreeCount

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif

open QAlgorithms.Complexity Distillation HonestSourceEval UnaryTupleArithmetic

/-- Every four-ary resource tree is complete before it can be consumed
by the fourteen-ary CCZ stage. The count uses the public job roster. -/
def protocolFourDistillationRounds (lam : ℕ) (C : TargetCircuit) : ℕ :=
  let μ := protocolScale lam C.encode.length
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  ((protocolPreparationJobs lam C).filter fun k => decide (k ≠ .ccz)).length * distillationRounds ell

private theorem fourJobCount_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ jobs : List PreparationTreeKind,
      f (preparationJobsCode jobs) = unary ((jobs.filter fun k => decide (k ≠ .ccz)).length) := by
  let emit (w : Str) := unary ((!w.getD 0 false).toNat)
  obtain ⟨f,hf,h⟩ := FiniteStateReadout.bounded_polytime 3 emit
  obtain ⟨count,hCount,hc⟩ := StackMachineComposition.TupleMap.map_polytime hf
  have hAt (k : PreparationTreeKind) : f k.code = if k ≠ .ccz then [true] else [] := by
    rw [h _ (by cases k <;> decide)]
    cases k <;> rfl
  refine ⟨count,hCount,?_⟩
  intro jobs
  rw [preparationJobsCode,hc,List.flatMap_map]
  induction jobs with
  | nil => rfl
  | cons k ks ih =>
    have h : f k.code = if k ≠ .ccz then [true] else [] := hAt k
    change f k.code ++ ks.flatMap (fun a => f a.code) = _
    rw [h,ih]
    by_cases hk : k = .ccz
    · subst k
      simp
    · simp [hk,unary,List.replicate_succ]

attribute [local irreducible] protocolScale protocolPreparationJobs

/-- The fixed chronological horizon for all four-ary internal nodes has
a uniform polynomial-time program on the original common input. -/
theorem protocolFourDistillationRounds_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C, f (commonInput lam C) = unary (protocolFourDistillationRounds lam C) := by
  obtain ⟨jobs,hJobs,hj⟩ := protocolPreparationJobs_polytime
  obtain ⟨header,hHeader,hh⟩ := protocolPreparationTapeHeader_polytime
  obtain ⟨count,hCount,hc⟩ := fourJobCount_polytime
  obtain ⟨tree,hTree,ht⟩ := distillationRounds_polytime
  obtain ⟨leaves,hLeaves,hl⟩ := tupField_polytime (2 : Fin 4)
  obtain ⟨prod,hProd,hp⟩ := mul (argument (0 : Fin 2)) (argument 1)
  let size := tree ∘ leaves ∘ header
  have hSize : PolyTimeComputable size := hTree.comp (hLeaves.comp hHeader)
  refine ⟨fun w => prod (tup [count (jobs w),size w]),hProd.comp ((hCount.comp hJobs).tup2 hSize),?_⟩
  intro lam C
  let x := commonInput lam C
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let bits := HNTest.NativeMeasurement.protocolCoinPrecision μ
  let J := ((protocolPreparationJobs lam C).filter fun k => decide (k ≠ .ccz)).length
  have hLeaf : leaves (preparationTapeHeader μ) = unary (4^ell) :=
    hl ![unary (7^v),unary bits,unary (4^ell),unary (14^ell)]
  have hSize' : size x = unary (distillationRounds ell) := by
    change tree (leaves (header x)) = _
    have he : header x = preparationTapeHeader μ := hh lam C
    rw [he,hLeaf,ht]
  have hJ : count (jobs x) = unary J := by
    rw [show jobs x = preparationJobsCode (protocolPreparationJobs lam C) from hj lam C,hc]
  change prod (tup [count (jobs x),size x]) = unary (J*distillationRounds ell)
  rw [hJ,hSize']
  exact hp ![J,distillationRounds ell]

end QSampVerif
