import Theorems.Lem_QSampVerif_NativeSharedPipelineRound
import Theorems.Lem_QSampVerif_NativeRoutedLookup
import Theorems.Lem_QSampVerif_NativeTemplateStream

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing UnaryTupleArithmetic HonestSourceEval NativeRoundSerializer BoundedStackExecution
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

/-- Appending scratch space leaves the original round's wire addresses
and simultaneous gate layers in their original order. -/
def widenPipelinePrefixStep {n ambient : ℕ} (hle : n ≤ ambient) (s : RoundStep n) : RoundStep ambient :=
  let e := Fin.castLEEmb hle
  ⟨s.inW.map e,Steane.embedCircuit e s.circ,s.outW.map e⟩

private theorem widenPipelinePrefixStep_code {n ambient : ℕ} (hle : n ≤ ambient) (s : RoundStep n) :
    roundCode (widenPipelinePrefixStep hle s) = roundCode s := by
  let e := Fin.castLEEmb hle
  have hW (xs : List (Fin n)) : wireList (xs.map e) = wireList xs := by
    simp only [wireList,List.map_map,Function.comp_def]
    rfl
  have hg (g : Instr n) : encInstr (Steane.embedInstr e g) = encInstr g := by cases g <;> rfl
  have hg' (l : List (Instr n)) : (l.map (Steane.embedInstr e)).map encInstr = l.map encInstr := by
    rw [List.map_map]
    exact List.map_congr_left fun g _ => hg g
  have hc : encCirc (Steane.embedCircuit e s.circ) = encCirc s.circ := by
    simp only [Steane.embedCircuit,encCirc,List.map_map,Function.comp_def]
    exact congrArg encStr (List.map_congr_left fun l _ => congrArg encStr (hg' l))
  change tup [wireList (s.inW.map e),encCirc (Steane.embedCircuit e s.circ),wireList (s.outW.map e)] = _
  rw [hW,hc,hW]
  rfl

/-- Every scheduled Eval round reuses the original data core and appends
only its private scratch, with no overlap with earlier rounds. -/
noncomputable def sharedPipelineAt (P : Prover) (d : PipelineBounds) (hData : d.data = P.n) (rounds : ℕ)
    (i : Fin rounds) : SharedPipelinePlacement A where
  bounds := d
  ambient := P.n+rounds*(d.width A-d.data)
  fresh := P.n+i.val*(d.width A-d.data)
  afterData := by rw [hData]; omega
  fits := by
    rw [Nat.add_assoc,← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt) _

noncomputable def appendSharedPipeline (P : Prover) (d : PipelineBounds) (hData : d.data = P.n) (rounds : ℕ) : Prover where
  n := P.n+rounds*(d.width A-d.data)
  steps := P.steps.map (widenPipelinePrefixStep (Nat.le_add_right ..)) ++
    List.ofFn (fun i => (sharedPipelineAt A P d hData rounds i).step A)

theorem appendSharedPipeline_rounds (P : Prover) (d : PipelineBounds) (hData : d.data = P.n) (rounds : ℕ) :
    (appendSharedPipeline A P d hData rounds).steps.length = P.steps.length+rounds := by
  let ts : List (RoundStep (P.n+rounds*(d.width A-d.data))) :=
    List.ofFn (fun i : Fin rounds => (sharedPipelineAt A P d hData rounds i).step A)
  change ((P.steps.map (widenPipelinePrefixStep (Nat.le_add_right ..)))++ts).length = _
  rw [List.length_append,List.length_map,show ts.length = rounds from List.length_ofFn]

theorem appendSharedPipeline_valid (P : Prover) (hP : P.Valid) (d : PipelineBounds) (hData : d.data = P.n) (rounds : ℕ) :
    (appendSharedPipeline A P d hData rounds).Valid := by
  intro s hs
  obtain h | h := List.mem_append.mp hs
  · obtain ⟨old,ho,rfl⟩ := List.mem_map.mp h
    obtain ⟨hi,hout,hl⟩ := hP old ho
    let e := Fin.castLEEmb (Nat.le_add_right P.n (rounds*(d.width A-d.data)))
    exact ⟨hi.map e.injective,hout.map e.injective,NativeRoutedLookup.embedCircuit_valid e old.circ hl⟩
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (show s ∈ List.ofFn _ from h)
    exact (sharedPipelineAt A P d hData rounds i).step_valid A

/-- The common public sizes of the repeated authenticated Eval rounds. -/
def appendPipelineArgs (d : PipelineBounds) (rounds : ℕ) : Fin 6 → ℕ :=
  ![d.cap,d.time,d.data,d.gates,d.reports,rounds]

private theorem pipelineWorkspace_program {k : ℕ} (cap time data gates reports : (Fin k → ℕ) → ℕ)
    (hCap : HasProgram cap) (hTime : HasProgram time) (hData : HasProgram data) (hGates : HasProgram gates)
    (hReports : HasProgram reports) :
    HasProgram (fun a : Fin k → ℕ => Padded.width A (cap a) (time a)+width (data a) (gates a) (reports a)-data a) :=
  sub (add (compilerWidth_hasProgram A hCap hTime) (width_hasProgram hData hGates hReports)) hData

private theorem sharedPipelineTail_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (P : Prover) (d : PipelineBounds) (hData : d.data = P.n) (rounds : ℕ),
      f (input (appendPipelineArgs d rounds)) =
        tup (List.ofFn fun i => roundCode ((sharedPipelineAt A P d hData rounds i).step A)) := by
  obtain ⟨step,hStep,hs⟩ := sharedPipelineRound_polytime A
  let fresh (a : Fin 7 → ℕ) := a 2+a 6*(Padded.width A (a 0) (a 1)+width (a 2) (a 3) (a 4)-a 2)
  have hScratch := pipelineWorkspace_program A (fun a : Fin 7 → ℕ => a 0) (fun a => a 1) (fun a => a 2)
    (fun a => a 3) (fun a => a 4) (argument 0) (argument 1) (argument 2) (argument 3) (argument 4)
  have hFresh : HasProgram fresh := add (argument 2) (mul (argument 6) hScratch)
  let fields : Fin 6 → (Fin 7 → ℕ) → ℕ := ![fun a => a 0,fun a => a 1,fun a => a 2,fun a => a 3,fun a => a 4,fresh]
  have hFields (i : Fin 6) : HasProgram (fields i) := by
    fin_cases i
    · exact argument 0
    · exact argument 1
    · exact argument 2
    · exact argument 3
    · exact argument 4
    · exact hFresh
  obtain ⟨pack,hPack,hp⟩ := repack_polytime fields hFields
  let emit := selfDelim ∘ step ∘ pack
  have hEmit : PolyTimeComputable emit := StringTransducers.selfDelim_polytime.comp (hStep.comp hPack)
  obtain ⟨f,hf,h⟩ := NativeTemplateStream.indexedTupleRows_polytime hEmit (argument (5 : Fin 6))
  refine ⟨f,hf,?_⟩
  intro P d hData rounds
  let a := appendPipelineArgs d rounds
  let code (i : Fin rounds) := roundCode ((sharedPipelineAt A P d hData rounds i).step A)
  have hAt (i : Fin rounds) : emit (input (Fin.snoc a i.val)) = selfDelim (code i) := by
    let R := sharedPipelineAt A P d hData rounds i
    have hArgs : (fun j => fields j (Fin.snoc a i.val)) = R.args A := by
      funext j
      fin_cases j
      all_goals simp only [fields,a,appendPipelineArgs,SharedPipelinePlacement.args,R,sharedPipelineAt]
      all_goals try rfl
      change d.data+i.val*(d.width A-d.data) = P.n+i.val*(d.width A-d.data)
      rw [hData]
    change selfDelim (step (pack (input (Fin.snoc a i.val)))) = _
    rw [hp,hArgs,hs]
  change f (input a) = tup (List.ofFn code)
  rw [h,show a 5 = rounds from rfl,← TicketRows.finRange_values,List.flatMap_map]
  change (List.finRange rounds).flatMap (fun i => emit (input (Fin.snoc a i.val))) = _
  rw [List.flatMap_congr (fun i _ => hAt i)]
  simp only [tup,List.ofFn_eq_map,List.flatMap_map]

/-- Compile the widened original prover and every additional Eval round
uniformly, appending a fresh interpreter interval for each round. -/
theorem appendSharedPipeline_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (P : Prover) (d : PipelineBounds) (hData : d.data = P.n) (rounds : ℕ),
      f (tup [P.encode,input (appendPipelineArgs d rounds)]) = (appendSharedPipeline A P d hData rounds).encode := by
  obtain ⟨tail,hTail,ht⟩ := sharedPipelineTail_polytime A
  have hWork := pipelineWorkspace_program A (fun a : Fin 6 → ℕ => a 0) (fun a => a 1) (fun a => a 2)
    (fun a => a 3) (fun a => a 4) (argument 0) (argument 1) (argument 2) (argument 3) (argument 4)
  obtain ⟨size,hSize,hn⟩ := add (argument (2 : Fin 6)) (mul (argument 5) hWork)
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let old := field 1 ∘ field 0
  have hOld : PolyTimeComputable old := (hField 1).comp (hField 0)
  let payload (w : Str) := old w ++ tail (field 1 w)
  have hPayload : PolyTimeComputable payload := hOld.append (hTail.comp (hField 1))
  refine ⟨fun w => tup [size (field 1 w),payload w],(hSize.comp (hField 1)).tup2 hPayload,?_⟩
  intro P d hData rounds
  let params := input (appendPipelineArgs d rounds)
  let w := tup [P.encode,params]
  let original := tup (P.steps.map roundCode)
  let new : List (RoundStep (P.n+rounds*(d.width A-d.data))) :=
    List.ofFn fun i : Fin rounds => (sharedPipelineAt A P d hData rounds i).step A
  have h0 : field 0 w = P.encode := hF 0 ![P.encode,params]
  have h1 : field 1 w = params := hF 1 ![P.encode,params]
  have hOriginal : old w = original := by
    change field 1 (field 0 w) = _
    rw [h0]
    exact hF 1 ![unary P.n,original]
  have hN : size (field 1 w) = unary (appendSharedPipeline A P d hData rounds).n := by
    rw [h1,show params = input (appendPipelineArgs d rounds) from rfl,hn]
    change unary (d.data+rounds*(d.width A-d.data)) = unary (P.n+rounds*(d.width A-d.data))
    rw [hData]
  have hTailCode : tail (field 1 w) = tup (new.map roundCode) := by
    rw [h1,show params = input (appendPipelineArgs d rounds) from rfl,ht P d hData rounds]
    let stepAt (i : Fin rounds) : RoundStep (P.n+rounds*(d.width A-d.data)) :=
      (sharedPipelineAt A P d hData rounds i).step A
    change tup (List.ofFn (roundCode ∘ stepAt)) = tup ((List.ofFn stepAt).map roundCode)
    rw [List.map_ofFn]
  have hPayloadEq : payload w = tup ((appendSharedPipeline A P d hData rounds).steps.map roundCode) := by
    change old w ++ tail (field 1 w) = tup (((P.steps.map (widenPipelinePrefixStep (Nat.le_add_right ..)))++new).map roundCode)
    rw [hOriginal,hTailCode,List.map_append,List.map_map]
    have hSame : P.steps.map (roundCode ∘ widenPipelinePrefixStep (Nat.le_add_right P.n (rounds*(d.width A-d.data)))) =
        P.steps.map roundCode := List.map_congr_left fun s _ => widenPipelinePrefixStep_code _ s
    rw [hSame]
    simp only [original,tup,List.flatMap_append]
  change tup [size (field 1 w),payload w] = _
  rw [hN,hPayloadEq]
  rfl

/-- A uniformly prescribed authenticated horizon and uniformly computed
interpreter bounds extend any already implemented honest QPT front. -/
theorem appendSharedPipeline_qpt (P : ℕ → TargetCircuit → Prover) (hP : IsQPTProver P)
    (bounds : ℕ → TargetCircuit → PipelineBounds) (rounds : ℕ → TargetCircuit → ℕ)
    (hData : ∀ lam C, (bounds lam C).data = (P lam C).n)
    (hBounds : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = input (appendPipelineArgs (bounds lam C) (rounds lam C))) :
    IsQPTProver (fun lam C => appendSharedPipeline A (P lam C) (bounds lam C) (hData lam C) (rounds lam C)) := by
  obtain ⟨valid,encode,hEncode,he⟩ := hP
  obtain ⟨param,hParam,hp⟩ := hBounds
  obtain ⟨append,hAppend,ha⟩ := appendSharedPipeline_polytime A
  refine ⟨fun lam C => appendSharedPipeline_valid A (P lam C) (valid lam C) _ _ _,
    fun w => append (tup [encode w,param w]),hAppend.comp (hEncode.tup2 hParam),?_⟩
  intro lam C
  change append (tup [encode (commonInput lam C),param (commonInput lam C)]) = _
  rw [he,hp,ha (P lam C) (bounds lam C) (hData lam C)]

end QSampVerif.NativeEvalProgram
