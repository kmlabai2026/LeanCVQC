import Theorems.Lem_QSampVerif_ProtocolPreparationCoinWidths
import Theorems.Lem_QSampVerif_UnaryVariableDivision

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- One native node runs the outer encoder, every grouped injection read,
the syndrome read, the outer decoder and its eleven authenticated H reads. -/
inductive CCZDistillationRound where
  | outerEncoder
  | use (child : Fin 14) (stage : Fin 10)
  | syndrome
  | outerDecoder
  | decoderH (stage : Fin 11)

def cczDistillationNodeRounds : ℕ := 1+14*10+1+1+11

def cczDistillationRoundAt (i : Fin cczDistillationNodeRounds) : CCZDistillationRound :=
  if i.val = 0 then .outerEncoder
  else if h : i.val < 1+14*10 then
    let p := (finProdFinEquiv : Fin 14 × Fin 10 ≃ Fin (14*10)).symm ⟨i.val-1,by omega⟩
    .use p.1 p.2
  else if i.val = 1+14*10 then .syndrome
  else if i.val = 1+14*10+1 then .outerDecoder
  else .decoderH ⟨i.val-(1+14*10+1+1),by have := i.isLt; unfold cczDistillationNodeRounds at this; omega⟩

theorem cczDistillationRoundAt_encoder : cczDistillationRoundAt ⟨0,by decide⟩ = .outerEncoder := rfl

theorem cczDistillationRoundAt_use (i : Fin 14) (s : Fin 10) :
    cczDistillationRoundAt ⟨1+(finProdFinEquiv (i,s)).val,by
      have h := (finProdFinEquiv (i,s)).isLt
      unfold cczDistillationNodeRounds
      omega⟩ = .use i s := by
  let j := (finProdFinEquiv : Fin 14 × Fin 10 ≃ Fin (14*10)) (i,s)
  have h0 : 1+j.val ≠ 0 := by omega
  have h1 : 1+j.val < 1+14*10 := Nat.add_lt_add_left j.isLt _
  unfold cczDistillationRoundAt
  change (if 1+j.val = 0 then CCZDistillationRound.outerEncoder else _) = _
  rw [if_neg h0, dif_pos h1]
  have hIndex : (⟨1+j.val-1,by omega⟩ : Fin (14*10)) = j := Fin.ext (by
    change 1+j.val-1 = j.val
    omega)
  rw [hIndex]
  change CCZDistillationRound.use ((finProdFinEquiv : Fin 14 × Fin 10 ≃ Fin (14*10)).symm j).1
    ((finProdFinEquiv : Fin 14 × Fin 10 ≃ Fin (14*10)).symm j).2 = _
  rw [show (finProdFinEquiv : Fin 14 × Fin 10 ≃ Fin (14*10)).symm j = (i,s) from Equiv.symm_apply_apply _ _]

theorem cczDistillationRoundAt_syndrome : cczDistillationRoundAt ⟨141,by decide⟩ = .syndrome := rfl

theorem cczDistillationRoundAt_decoder : cczDistillationRoundAt ⟨142,by decide⟩ = .outerDecoder := rfl

theorem cczDistillationRoundAt_hadamard (j : Fin 11) :
    cczDistillationRoundAt ⟨143+j.val,by have := j.isLt; unfold cczDistillationNodeRounds; omega⟩ = .decoderH j := by
  have h0 : 143+j.val ≠ 0 := by omega
  have h1 : ¬ 143+j.val < 141 := by omega
  have h2 : 143+j.val ≠ 141 := by omega
  have h3 : 143+j.val ≠ 142 := by omega
  unfold cczDistillationRoundAt
  rw [if_neg h0,dif_neg h1,if_neg h2,if_neg h3]
  congr 1
  exact Fin.ext (by change 143+j.val-143 = j.val; omega)

/-- The public chronological count runs the full fourteen-ary tree for
each CCZ root job in the common preparation roster. -/
def protocolCCZDistillationRounds (lam : ℕ) (C : TargetCircuit) : ℕ :=
  let μ := protocolScale lam C.encode.length
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  ((protocolPreparationJobs lam C).filter fun k => decide (k = .ccz)).length *
    (cczDistillationNodes ell * cczDistillationNodeRounds)

theorem cczPreparationJobCount_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ jobs : List PreparationTreeKind,
      f (preparationJobsCode jobs) = unary ((jobs.filter fun k => decide (k = .ccz)).length) := by
  let emit (w : Str) := unary (w.getD 0 false).toNat
  obtain ⟨f,hf,h⟩ := FiniteStateReadout.bounded_polytime 3 emit
  obtain ⟨count,hCount,hc⟩ := StackMachineComposition.TupleMap.map_polytime hf
  have hAt (k : PreparationTreeKind) : f k.code = if k = .ccz then [true] else [] := by
    rw [h _ (by cases k <;> decide)]
    cases k <;> rfl
  refine ⟨count,hCount,?_⟩
  intro jobs
  rw [preparationJobsCode,hc,List.flatMap_map]
  induction jobs with
  | nil => rfl
  | cons k ks ih =>
    change f k.code ++ ks.flatMap (fun a => f a.code) = _
    rw [hAt,ih]
    by_cases hk : k = .ccz
    · subst k
      simp [unary,List.replicate_succ]
    · simp [hk]

theorem cczDistillationNodeCount_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ depth, f (unary (14^depth)) = unary (cczDistillationNodes depth) := by
  obtain ⟨f,hf,h⟩ := UnaryVariableDivision.div (sub (argument (0 : Fin 1)) (constant 1)) (constant 13)
  refine ⟨f ∘ selfDelim,hf.comp StringTransducers.selfDelim_polytime,?_⟩
  intro depth
  have hi : selfDelim (unary (14^depth)) = input (![14^depth] : Fin 1 → ℕ) := by simp [input,tup]
  change f (selfDelim (unary (14^depth))) = _
  rw [hi,h]
  rfl

attribute [local irreducible] protocolScale protocolPreparationJobs

theorem protocolCCZDistillationRounds_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C, f (commonInput lam C) = unary (protocolCCZDistillationRounds lam C) := by
  obtain ⟨jobs,hJobs,hj⟩ := protocolPreparationJobs_polytime
  obtain ⟨header,hHeader,hh⟩ := protocolPreparationTapeHeader_polytime
  obtain ⟨count,hCount,hc⟩ := cczPreparationJobCount_polytime
  obtain ⟨nodes,hNodes,hn⟩ := cczDistillationNodeCount_polytime
  obtain ⟨leaves,hLeaves,hl⟩ := tupField_polytime (3 : Fin 4)
  obtain ⟨total,hTotal,ht⟩ := mul (argument (0 : Fin 2)) (mul (argument 1) (constant cczDistillationNodeRounds))
  let size := nodes ∘ leaves ∘ header
  have hSize : PolyTimeComputable size := hNodes.comp (hLeaves.comp hHeader)
  refine ⟨fun w => total (tup [count (jobs w),size w]),hTotal.comp ((hCount.comp hJobs).tup2 hSize),?_⟩
  intro lam C
  let x := commonInput lam C
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let bits := HNTest.NativeMeasurement.protocolCoinPrecision μ
  let countCCZ := ((protocolPreparationJobs lam C).filter fun k => decide (k = .ccz)).length
  have hl' : leaves (preparationTapeHeader μ) = unary (14^ell) :=
    hl ![unary (7^v),unary bits,unary (4^ell),unary (14^ell)]
  have hSize' : size x = unary (cczDistillationNodes ell) := by
    change nodes (leaves (header x)) = _
    rw [show header x = preparationTapeHeader μ from hh lam C,hl',hn]
  have hCount' : count (jobs x) = unary countCCZ := by
    rw [show jobs x = preparationJobsCode (protocolPreparationJobs lam C) from hj lam C,hc]
  change total (tup [count (jobs x),size x]) = unary (countCCZ*(cczDistillationNodes ell*cczDistillationNodeRounds))
  rw [hCount',hSize']
  exact ht ![countCCZ,cczDistillationNodes ell]

/-- The root occurrence, bottom-up node ordinal and local operation for
the same absolute round within the CCZ stage. -/
def cczDistillationRoundAddress (depth k : ℕ) : ℕ × ℕ × ℕ :=
  let node := k/cczDistillationNodeRounds
  (node/cczDistillationNodes depth,node%cczDistillationNodes depth,k%cczDistillationNodeRounds)

theorem cczDistillationRoundAddress_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ depth k, let a := cczDistillationRoundAddress depth k
      f (tup [unary (14^depth),unary k]) = tup [unary a.1,unary a.2.1,unary a.2.2] := by
  let count := UnaryVariableDivision.div (sub (argument (0 : Fin 2)) (constant 1)) (constant 13)
  let ordinal := UnaryVariableDivision.div (argument (1 : Fin 2)) (constant cczDistillationNodeRounds)
  let root := UnaryVariableDivision.div ordinal count
  let node := sub ordinal (mul root count)
  let localRound := sub (argument (1 : Fin 2)) (mul ordinal (constant cczDistillationNodeRounds))
  let groups (a : Fin 2 → ℕ) := a 1 / cczDistillationNodeRounds
  let nodes (a : Fin 2 → ℕ) := (a 0-1)/13
  let out : Fin 3 → (Fin 2 → ℕ) → ℕ :=
    ![fun a => groups a / nodes a,fun a => groups a-(groups a/nodes a)*nodes a,
      fun a => a 1-groups a*cczDistillationNodeRounds]
  have h (i : Fin 3) : HasProgram (out i) := by
    fin_cases i
    · exact root
    · exact node
    · exact localRound
  obtain ⟨f,hf,hs⟩ := repack_polytime out h
  refine ⟨f,hf,?_⟩
  intro depth k a
  change f (input (![14^depth,k] : Fin 2 → ℕ)) = _
  rw [hs]
  let ordinal := k/cczDistillationNodeRounds
  let count := cczDistillationNodes depth
  change tup [unary (ordinal/count),unary (ordinal-(ordinal/count)*count),
    unary (k-ordinal*cczDistillationNodeRounds)] = tup [unary (ordinal/count),unary (ordinal%count),
      unary (k%cczDistillationNodeRounds)]
  rw [Nat.mod_eq_sub_mul_div,Nat.mod_eq_sub_mul_div]
  simp only [Nat.mul_comm]
  rfl

end QSampVerif
