import Theorems.Lem_QSampVerif_RSPSyntheticNativeRound
import Theorems.Lem_QSampVerif_NativeRelativeArena

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeMeasurement Turing
open NativeFixedTranscript NativeTapeTemplate BoundedStackExecution E261Clock
open AdaptiveArena

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private theorem liftTemplate_append {n m : ℕ} (e : Fin n ↪ Fin m) (l r : Template n) :
    liftSyntheticTemplate e (l++r) = liftSyntheticTemplate e l++liftSyntheticTemplate e r := List.map_append

private theorem liftTemplate_literal {n m : ℕ} (e : Fin n ↪ Fin m) (w : Str) :
    liftSyntheticTemplate e (literal w) = literal w := by
  simp only [liftSyntheticTemplate,literal,List.map_map]
  rfl

private theorem liftTemplate_tuple {n m : ℕ} (e : Fin n ↪ Fin m) (parts : List (Template n)) :
    liftSyntheticTemplate e (tuple parts) = tuple (parts.map (liftSyntheticTemplate e)) := by
  have hPad (p : Template n) : liftSyntheticTemplate e (pad p) = pad (liftSyntheticTemplate e p) := by
    simp only [liftSyntheticTemplate,pad,List.map_flatMap,List.flatMap_map]
    rfl
  induction parts with
  | nil => rfl
  | cons p parts ih =>
    change liftSyntheticTemplate e ((pad p++[Sum.inl false])++tuple parts) =
      (pad (liftSyntheticTemplate e p)++[Sum.inl false])++tuple (parts.map (liftSyntheticTemplate e))
    rw [liftTemplate_append,liftTemplate_append,hPad,ih]
    rfl

private theorem liftTemplate_comp {n m k : ℕ} (e : Fin n ↪ Fin m) (g : Fin m ↪ Fin k) (w : Template n) :
    liftSyntheticTemplate g (liftSyntheticTemplate e w) = liftSyntheticTemplate (e.trans g) w := by
  unfold liftSyntheticTemplate
  rw [List.map_map]
  apply List.map_congr_left
  intro a _
  cases a <;> rfl

private theorem liftTemplate_clipped {P : Prover} {n m : ℕ} (e : Fin n ↪ Fin m) (D : AdaptiveRawTape P n) (i cap : ℕ) :
    liftSyntheticTemplate e (D.clippedTemplate i cap) = (liftTape e D).clippedTemplate i cap := by
  cases hi : P.steps[i]? with
  | none => rw [D.clippedTemplate_none i cap hi,(liftTape e D).clippedTemplate_none i cap hi]; rfl
  | some s =>
    rw [D.clippedTemplate_some i cap s hi,(liftTape e D).clippedTemplate_some i cap s hi]
    simp only [liftTape,liftSyntheticTemplate,List.map_ofFn]
    rfl

theorem liftTemplate_replyTail {P : Prover} {n m : ℕ} (e : Fin n ↪ Fin m) (D : AdaptiveRawTape P n) (i cap : ℕ) :
    liftSyntheticTemplate e (D.clippedReplyTailTemplate i cap) = (liftTape e D).clippedReplyTailTemplate i cap := by
  simp only [AdaptiveRawTape.clippedReplyTailTemplate,liftTemplate_tuple,List.map_flatMap,List.map_cons,List.map_nil,
    liftTemplate_clipped]
  rfl

theorem liftTemplate_request {n m : ℕ} (e : Fin n ↪ Fin m) (x later : Str)
    (payload : (Fin 9 → Axis) → Qubits 9 → Str × Str) (padding : List (Str × Str))
    (measured bell tail : Template n) :
    liftSyntheticTemplate e (rspProtectedSyntheticRequestTemplate x later payload measured padding bell tail) =
      rspProtectedSyntheticRequestTemplate x later payload (liftSyntheticTemplate e measured) padding
        (liftSyntheticTemplate e bell) (liftSyntheticTemplate e tail) := by
  simp only [rspProtectedSyntheticRequestTemplate,liftTemplate_tuple,List.map_cons,List.map_nil,liftTemplate_literal,
    liftTemplate_append]

/-- The fixed classical inputs and the two protected label/reply readers
from the immutable header of the physical tape. The compiled callback
needs no dynamic source key slots. -/
structure SyntheticSuffixData (header : ℕ) where
  common : Str
  later : Str
  row : (Fin 9 → Axis) → Qubits 9 → Str × Str
  padding : List (Str × Str)
  messageCap : ℕ
  measured : Template header
  bell : Template header

namespace SyntheticSuffixData

variable {header : ℕ} (A : SyntheticSuffixData header)

def headerPanel (P : Prover) : Fin header ↪ Fin (recordWidth P header) := Fin.castLEEmb (Nat.le_add_right ..)

def headerTape (P : Prover) (block : ℕ) : Fin header ↪ Fin (tapeWidth P header block) :=
  (headerPanel (header := header) P).trans (recordSource P header block)

/-- Immutable read-only input for the machine in each chronological
round, including the original cap and copied reply history. -/
noncomputable def stageInput (P : Prover) (i : ℕ) : Template (recordWidth P header) :=
  tuple [literal (unary A.messageCap),
    rspProtectedSyntheticRequestTemplate A.common A.later A.row
      (liftSyntheticTemplate (headerPanel P) A.measured) A.padding
      (liftSyntheticTemplate (headerPanel P) A.bell) ((reportTape P header).clippedReplyTailTemplate i A.messageCap)]

noncomputable def measuredTape (P : Prover) (block : ℕ) : Template (tapeWidth P header block) :=
  liftSyntheticTemplate (headerTape P block) A.measured

noncomputable def bellTape (P : Prover) (block : ℕ) : Template (tapeWidth P header block) :=
  liftSyntheticTemplate (headerTape P block) A.bell

private theorem stageInput_route (P : Prover) (work scratch i : ℕ) :
    liftSyntheticTemplate (stageLayout P header work scratch i).source (A.stageInput P i) =
      tuple [literal (unary A.messageCap),rspProtectedSyntheticRequestTemplate A.common A.later A.row
        (A.measuredTape P (work+scratch)) A.padding (A.bellTape P (work+scratch))
        ((fullReportTape P header (work+scratch)).clippedReplyTailTemplate i A.messageCap)] := by
  simp only [stageLayout,stageInput,liftTemplate_tuple,List.map_cons,List.map_nil,liftTemplate_literal,
    liftTemplate_request,liftTemplate_comp,liftTemplate_replyTail,measuredTape,bellTape,headerTape,fullReportTape]

private theorem initial_preserved (P : Prover) (work scratch i : ℕ) (s : RoundStep P.n) (hi : P.steps[i]? = some s)
    (a b : Qubits (tapeWidth P header (work+scratch)))
    (h : ∀ p, p ∉ Set.range (stageLayout P header work scratch i).work →
      p ∉ Set.range ((fullReportTape P header (work+scratch)).dst i s hi) → b p = a p) :
    protectedInitialRecord (A.measuredTape P (work+scratch)) (A.bellTape P (work+scratch)) b =
      protectedInitialRecord (A.measuredTape P (work+scratch)) (A.bellTape P (work+scratch)) a := by
  have he : b ∘ headerTape P (work+scratch) = a ∘ headerTape P (work+scratch) := by
    funext j
    have hj : (headerTape P (work+scratch) j).val < header := j.isLt
    obtain ⟨hWork,hDst⟩ := header_off_stage P header work scratch i s hi (headerTape P (work+scratch) j) hj
    exact h _ hWork hDst
  simp only [protectedInitialRecord,measuredTape,bellTape,instantiate_liftSyntheticTemplate,he]

private theorem stepCost_le_size (P : Prover) (i : ℕ) (s : RoundStep P.n) (hi : P.steps[i]? = some s) :
    s.inW.length+numInstr s.circ+s.outW.length ≤ P.size := by
  obtain ⟨hIndex,hStep⟩ := List.getElem?_eq_some_iff.mp hi
  let cost (r : RoundStep P.n) := r.inW.length+numInstr r.circ+r.outW.length
  have h (steps : List (RoundStep P.n)) (hMem : s ∈ steps) : cost s ≤ (steps.map cost).sum := by
    induction steps with
    | nil => simp at hMem
    | cons r steps ih =>
      simp only [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp hMem with hs | hs
      · rw [hs]
        exact Nat.le_add_right ..
      · exact (ih hs).trans (Nat.le_add_left ..)
  have hs : s ∈ P.steps := hStep ▸ List.getElem_mem hIndex
  exact (h P.steps hs).trans (Nat.le_add_left ..)

/-- Budget for the same fixed controller across all original round
layouts, allowing repeated input addresses and all actual reports. -/
def stageGateBound (P : Prover) (cap packedGates : ℕ) : ℕ :=
  4*cap+packedGates+P.size*(3+35*(126*(P.size+1)+92))+P.size

private noncomputable def compiledStageWithBudget (P : Prover) {send clipped : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id clipped) [∀ k, Fintype (M.tm.Γ k)]
    (hClip : ∀ (cap : ℕ) (request : Str), clipped (tup [unary cap,request]) = (send request).take cap)
    (cap t scratch : ℕ) (hTime : ∀ i < P.steps.length, M.time.eval (A.stageInput P i).length ≤ t)
    (hCap : ∀ i < P.steps.length, (A.stageInput P i).length+t*pushMax M.tm.m ≤ cap)
    (hSize : ∀ (i : ℕ) (s : RoundStep P.n), P.steps[i]? = some s → s.inW.length ≤ 2*cap)
    (hScratch : ∀ (i : ℕ) (s : RoundStep P.n), P.steps[i]? = some s → s.inW.length+4 ≤ scratch) (i : ℕ) :
    let work := Padded.width M.toTM2ComputableAux cap t
    let block := work+scratch
    {r : (fullReportTape P header block).CompiledRound (syntheticReplayNext send A.common A.later A.row A.padding A.messageCap)
      (protectedInitialRecord (A.measuredTape P block) (A.bellTape P block)) (blank P header block) i P.steps[i]? //
        r.budget ≤ stageGateBound P cap (numInstr (Padded.circuit M.toTM2ComputableAux cap t))} :=
  let work := Padded.width M.toTM2ComputableAux cap t
  let block := work+scratch
  match hi : P.steps[i]? with
  | none => ⟨(fullReportTape P header block).compileOmitted _ _ _ _ hi,Nat.zero_le _⟩
  | some s =>
    let round := compileSyntheticPresent (fullReportTape P header block) M hClip A.common A.later A.row A.padding
      A.messageCap (A.measuredTape P block) (A.bellTape P block) (blank P header block) i s hi cap t
      (stageLayout P header work scratch i) (A.stageInput P i) (stageScratch P header work scratch i s.inW.length (hScratch i s hi))
      (hSize i s hi) (stageScratch_off_work P header work scratch i s.inW.length (hScratch i s hi))
      (dst_off_work P header work scratch i i s hi) (stageWork_blank P header work scratch i)
      (stageScratch_blank P header work scratch i s.inW.length (hScratch i s hi)) (dst_blank P header block i s hi)
      (fun j => blank_future P header work scratch i j s hi) (fun j _ s h => dst_off_work P header work scratch i j s h)
      (initial_preserved A P work scratch i s hi) (hTime i (List.getElem?_eq_some_iff.mp hi).choose) (hCap i (List.getElem?_eq_some_iff.mp hi).choose) (A.stageInput_route P work scratch i)

    have hCost := stepCost_le_size P i s hi
    have hArity : s.inW.length ≤ P.size := by omega
    have hLoad : s.inW.length*(3+35*(126*(s.inW.length+1)+92)) ≤ P.size*(3+35*(126*(P.size+1)+92)) :=
      Nat.mul_le_mul hArity (by omega)
    ⟨round,by
      change 4*cap+numInstr (Padded.circuit M.toTM2ComputableAux cap t)+
        (s.inW.length*(3+35*(126*(s.inW.length+1)+92))+numInstr s.circ)+s.outW.length ≤ _
      unfold stageGateBound
      omega⟩

/-- All stages of the synthetic controller fit one explicit block layout.
The caller only bounds the original input arity and stack runtime. -/
noncomputable def compiledStage (P : Prover) {send clipped : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id clipped) [∀ k, Fintype (M.tm.Γ k)]
    (hClip : ∀ (cap : ℕ) (request : Str), clipped (tup [unary cap,request]) = (send request).take cap)
    (cap t scratch : ℕ) (hTime : ∀ i < P.steps.length, M.time.eval (A.stageInput P i).length ≤ t)
    (hCap : ∀ i < P.steps.length, (A.stageInput P i).length+t*pushMax M.tm.m ≤ cap)
    (hSize : ∀ (i : ℕ) (s : RoundStep P.n), P.steps[i]? = some s → s.inW.length ≤ 2*cap)
    (hScratch : ∀ (i : ℕ) (s : RoundStep P.n), P.steps[i]? = some s → s.inW.length+4 ≤ scratch) (i : ℕ) :
    let work := Padded.width M.toTM2ComputableAux cap t
    let block := work+scratch
    (fullReportTape P header block).CompiledRound (syntheticReplayNext send A.common A.later A.row A.padding A.messageCap)
      (protectedInitialRecord (A.measuredTape P block) (A.bellTape P block)) (blank P header block) i P.steps[i]? :=
  (A.compiledStageWithBudget P M hClip cap t scratch hTime hCap hSize hScratch i).val

private theorem compiledStage_budget_le (P : Prover) {send clipped : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id clipped) [∀ k, Fintype (M.tm.Γ k)]
    (hClip : ∀ (cap : ℕ) (request : Str), clipped (tup [unary cap,request]) = (send request).take cap)
    (cap t scratch : ℕ) (hTime : ∀ i < P.steps.length, M.time.eval (A.stageInput P i).length ≤ t)
    (hCap : ∀ i < P.steps.length, (A.stageInput P i).length+t*pushMax M.tm.m ≤ cap)
    (hSize : ∀ (i : ℕ) (s : RoundStep P.n), P.steps[i]? = some s → s.inW.length ≤ 2*cap)
    (hScratch : ∀ (i : ℕ) (s : RoundStep P.n), P.steps[i]? = some s → s.inW.length+4 ≤ scratch) (i : ℕ) :
    (A.compiledStage P M hClip cap t scratch hTime hCap hSize hScratch i).budget ≤
      stageGateBound P cap (numInstr (Padded.circuit M.toTM2ComputableAux cap t)) :=
  (A.compiledStageWithBudget P M hClip cap t scratch hTime hCap hSize hScratch i).property

/-- The assembled native circuit executes the original relative prover
schedule, including absent rounds, from its immutable protected row. -/
noncomputable def compiledSchedule (P : Prover) {send clipped : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id clipped) [∀ k, Fintype (M.tm.Γ k)]
    (hClip : ∀ (cap : ℕ) (request : Str), clipped (tup [unary cap,request]) = (send request).take cap)
    (cap t scratch : ℕ) (hTime : ∀ i < P.steps.length, M.time.eval (A.stageInput P i).length ≤ t)
    (hCap : ∀ i < P.steps.length, (A.stageInput P i).length+t*pushMax M.tm.m ≤ cap)
    (hSize : ∀ (i : ℕ) (s : RoundStep P.n), P.steps[i]? = some s → s.inW.length ≤ 2*cap)
    (hScratch : ∀ (i : ℕ) (s : RoundStep P.n), P.steps[i]? = some s → s.inW.length+4 ≤ scratch) :
    AdaptiveTapeSchedule P (tapeWidth P header (Padded.width M.toTM2ComputableAux cap t+scratch)) :=
  (fullReportTape P header _).assemble _ _ _ (A.compiledStage P M hClip cap t scratch hTime hCap hSize hScratch)

/-- The total gate count includes every original step and every adaptive
message loader once. The sequential work is linear in the time horizon
for the declared input and stack budgets. -/
theorem compiledSchedule_size_le (P : Prover) {send clipped : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id clipped) [∀ k, Fintype (M.tm.Γ k)]
    (hClip : ∀ (cap : ℕ) (request : Str), clipped (tup [unary cap,request]) = (send request).take cap)
    (cap t scratch : ℕ) (hTime : ∀ i < P.steps.length, M.time.eval (A.stageInput P i).length ≤ t)
    (hCap : ∀ i < P.steps.length, (A.stageInput P i).length+t*pushMax M.tm.m ≤ cap)
    (hSize : ∀ (i : ℕ) (s : RoundStep P.n), P.steps[i]? = some s → s.inW.length ≤ 2*cap)
    (hScratch : ∀ (i : ℕ) (s : RoundStep P.n), P.steps[i]? = some s → s.inW.length+4 ≤ scratch) (i rounds : ℕ) :
    numInstr ((A.compiledSchedule P M hClip cap t scratch hTime hCap hSize hScratch).circuit i rounds) ≤
      rounds*stageGateBound P cap (numInstr (Padded.circuit M.toTM2ComputableAux cap t)) := by
  unfold compiledSchedule
  refine ((fullReportTape P header _).assemble_cost _ _ _ _ i rounds).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range rounds, stageGateBound P cap (numInstr (Padded.circuit M.toTM2ComputableAux cap t)) :=
      Finset.sum_le_sum fun j _ => A.compiledStage_budget_le P M hClip cap t scratch hTime hCap hSize hScratch (i+j)
    _ = _ := by simp

private theorem tupleTemplate_append {n : ℕ} (left right : List (Template n)) :
    tuple (left++right) = tuple left++tuple right := List.flatMap_append

private theorem tupleTemplate_single_length {n : ℕ} (field : Template n) : (tuple [field]).length = 2*field.length+1 := by
  have hLen (f : Template n) : (instantiate (fun _ => false) f).length = f.length := List.length_map _
  rw [← hLen (tuple [field]),instantiate_tuple,List.map_cons,List.map_nil]
  simp only [tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,selfDelim_length,hLen]

private theorem clippedReplyTail_length_le {P : Prover} {n : ℕ} (D : AdaptiveRawTape P n) (i cap : ℕ) :
    (D.clippedReplyTailTemplate i cap).length ≤ i*(2*cap+2) := by
  induction i with
  | zero => simp [AdaptiveRawTape.clippedReplyTailTemplate,tuple]
  | succ i ih =>
    have hi : (D.clippedTemplate i cap).length ≤ cap := by
      have h := congrArg List.length (D.instantiate_clippedTemplate i cap (fun _ => false))
      rw [show (instantiate (fun _ => false) (D.clippedTemplate i cap)).length = _ from List.length_map _] at h
      exact h.trans_le (List.length_take_le ..)
    have hx : D.clippedReplyTailTemplate (i+1) cap = D.clippedReplyTailTemplate i cap++tuple [[],D.clippedTemplate i cap] := by
      unfold AdaptiveRawTape.clippedReplyTailTemplate
      rw [List.range_succ,List.flatMap_append,tupleTemplate_append]
      rfl
    rw [hx,List.length_append,show tuple [[],D.clippedTemplate i cap] = tuple [[]]++tuple [D.clippedTemplate i cap]
      from tupleTemplate_append [[]] [D.clippedTemplate i cap],List.length_append,tupleTemplate_single_length,
      tupleTemplate_single_length,Nat.add_mul,one_mul]
    simp only [List.length_nil,Nat.mul_zero,Nat.zero_add]
    omega

private theorem stageInput_length_eq (P : Prover) (i : ℕ) :
    (A.stageInput P i).length = (A.stageInput P 0).length+4*((reportTape P header).clippedReplyTailTemplate i A.messageCap).length := by
  let tail (k : ℕ) := (reportTape P header).clippedReplyTailTemplate k A.messageCap
  let inside (tail : Template (recordWidth P header)) := rspProtectedSyntheticRequestTemplate A.common A.later A.row
    (liftSyntheticTemplate (headerPanel P) A.measured) A.padding (liftSyntheticTemplate (headerPanel P) A.bell) tail
  have hInside (tail : Template (recordWidth P header)) : (inside tail).length = (inside []).length+2*tail.length := by
    let frame (r : Str × Str) := tup [r.1,r.2]
    let headerWord := selfDelim (tup (rspProtectedAdviceRows (fun a b => frame (A.row a b))))
    let immutable : List (Template (recordWidth P header)) := [literal A.common,literal A.later,
      literal headerWord++liftSyntheticTemplate (headerPanel P) A.measured,literal (tup (A.padding.map frame)),
      liftSyntheticTemplate (headerPanel P) A.bell]
    change (tuple (immutable++[tail])).length = (tuple (immutable++[[]])).length+2*tail.length
    rw [tupleTemplate_append,tupleTemplate_append,List.length_append,List.length_append,
      tupleTemplate_single_length,tupleTemplate_single_length]
    simp only [List.length_nil,Nat.mul_zero,Nat.zero_add]
    omega
  have hZero : tail 0 = [] := rfl
  change (tuple [literal (unary A.messageCap),inside (tail i)]).length =
    (tuple [literal (unary A.messageCap),inside (tail 0)]).length+4*(tail i).length
  have hPair (v : Template (recordWidth P header)) : tuple [literal (unary A.messageCap),v] =
      tuple [literal (unary A.messageCap)]++tuple [v] := tupleTemplate_append [_] [_]
  rw [hZero,hPair (inside (tail i)),hPair (inside []),List.length_append,List.length_append,
    tupleTemplate_single_length (inside (tail i)),tupleTemplate_single_length (inside []),hInside (tail i)]
  omega

/-- The same uniform stack budget fits all compiled stages. The protected
header width is fixed and later input grows linearly with the capped reply clock. -/
theorem stageInput_length_le (P : Prover) (i : ℕ) :
    (A.stageInput P i).length ≤ (A.stageInput P 0).length+4*(i*(2*A.messageCap+2)) := by
  rw [stageInput_length_eq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 4 (clippedReplyTail_length_le (reportTape P header) i A.messageCap)) _

/-- The controller's natural-coefficient runtime bound grows with input length. -/
theorem time_monotone (p : Polynomial ℕ) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro a b h
    simpa only [Polynomial.eval_add] using Nat.add_le_add (hp h) (hq h)
  | monomial k c =>
    intro a b h
    simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left c (Nat.pow_le_pow_left h k)

/-- Install any protected header into the concrete blank arena. All
report, stack, and loader cells start at zero. -/
def cleanTape (P : Prover) (block : ℕ) (a : Qubits header) : Qubits (tapeWidth P header block) :=
  fun p => if h : p.val < header then a ⟨p.val,h⟩ else false

theorem cleanTape_ready (P : Prover) (block : ℕ) (a : Qubits header) :
    AdaptiveRawTape.ready (blank P header block) 0 (cleanTape P block a) := by
  intro j hj p hp
  have hLower : header ≤ p.val := by
    have hRecords : header ≤ recordWidth P header := Nat.le_add_right ..
    have hBlock : recordWidth P header ≤ stageBase P header block j := Nat.le_add_right ..
    rcases hp with ⟨hn,_⟩ | hn <;> omega
  exact dif_neg (Nat.not_lt.mpr hLower)

/-- The protected header contributes a fixed input cost. Every later
report row adds at most its public cap and two string delimiters. -/
noncomputable def inputBudget (P : Prover) (rounds : ℕ) : ℕ :=
  (A.stageInput P 0).length+4*(rounds*(2*A.messageCap+2))

/-- The stack time and capacity are fixed polynomials in the request
width and the original loaded input arity. -/
noncomputable def stackTime {f : Str → Str} (P : Prover) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    (rounds : ℕ) : ℕ := M.time.eval (A.inputBudget P rounds)

noncomputable def stackCapacity {f : Str → Str} (P : Prover) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    (rounds : ℕ) : ℕ := A.inputBudget P rounds+(A.stackTime P M rounds)*pushMax M.tm.m+P.size+1

private theorem stageInput_le_budget (P : Prover) (rounds i : ℕ) (h : i ≤ rounds) :
    (A.stageInput P i).length ≤ A.inputBudget P rounds :=
  (A.stageInput_length_le P i).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ h)) _)

private theorem stack_time_bound {f : Str → Str} (P : Prover) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    (rounds i : ℕ) (h : i ≤ rounds) : M.time.eval (A.stageInput P i).length ≤ A.stackTime P M rounds :=
  time_monotone M.time (A.stageInput_le_budget P rounds i h)

private theorem stack_capacity_bound {f : Str → Str} (P : Prover) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    (rounds i : ℕ) (h : i ≤ rounds) :
    (A.stageInput P i).length+(A.stackTime P M rounds)*pushMax M.tm.m ≤ A.stackCapacity P M rounds := by
  have he := A.stageInput_le_budget P rounds i h
  unfold stackCapacity
  omega

private theorem input_arity_bound {f : Str → Str} (P : Prover) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    (rounds i : ℕ) (s : RoundStep P.n) (h : P.steps[i]? = some s) : s.inW.length ≤ 2*A.stackCapacity P M rounds := by
  have he := stepCost_le_size P i s h
  unfold stackCapacity
  omega

private theorem scratch_arity_bound (P : Prover) (extra i : ℕ) (s : RoundStep P.n) (h : P.steps[i]? = some s) :
    s.inW.length+4 ≤ P.size+4+extra := by
  have he := stepCost_le_size P i s h
  omega

/-- Compile all adaptive rounds with budgets chosen from the real bounded
horizon. The extra reserve can hold the terminal output controller. -/
noncomputable def scheduledSuffix {send clipped : Str → Str} (P : Prover)
    (M : TM2ComputableInPolyTime (id : Str → Str) id clipped) [∀ k, Fintype (M.tm.Γ k)]
    (hClip : ∀ (cap : ℕ) (request : Str), clipped (tup [unary cap,request]) = (send request).take cap)
    (rounds terminalReserve : ℕ) (hRounds : P.steps.length ≤ rounds) :
    let cap := A.stackCapacity P M rounds
    let t := A.stackTime P M rounds
    AdaptiveTapeSchedule P (tapeWidth P header (Padded.width M.toTM2ComputableAux cap t+(P.size+4+terminalReserve))) :=
  A.compiledSchedule P M hClip (A.stackCapacity P M rounds) (A.stackTime P M rounds) (P.size+4+terminalReserve)
    (fun i hi => A.stack_time_bound P M rounds i (hi.le.trans hRounds))
    (fun i hi => A.stack_capacity_bound P M rounds i (hi.le.trans hRounds))
    (A.input_arity_bound P M rounds) (scratch_arity_bound P terminalReserve)

/-- The concrete sequential suffix uses at most one stage budget for
each remaining original round. -/
theorem scheduledSuffix_numInstr_le {send clipped : Str → Str} (P : Prover)
    (M : TM2ComputableInPolyTime (id : Str → Str) id clipped) [∀ k, Fintype (M.tm.Γ k)]
    (hClip : ∀ (cap : ℕ) (request : Str), clipped (tup [unary cap,request]) = (send request).take cap)
    (rounds terminalReserve : ℕ) (hRounds : P.steps.length ≤ rounds) :
    let cap := A.stackCapacity P M rounds
    let t := A.stackTime P M rounds
    numInstr ((A.scheduledSuffix P M hClip rounds terminalReserve hRounds).circuit 0 rounds) ≤
      rounds*stageGateBound P cap (numInstr (Padded.circuit M.toTM2ComputableAux cap t)) := by
  intro cap t
  exact A.compiledSchedule_size_le P M hClip cap t _ _ _ _ _ 0 rounds

/-- The terminal callback needs the same protected request without the
extra unary cap used to clip a verifier message. -/
noncomputable def terminalInput (P : Prover) (rounds : ℕ) : Template (recordWidth P header) :=
  rspProtectedSyntheticRequestTemplate A.common A.later A.row
    (liftSyntheticTemplate (headerPanel P) A.measured) A.padding
    (liftSyntheticTemplate (headerPanel P) A.bell) ((reportTape P header).clippedReplyTailTemplate rounds A.messageCap)

theorem terminalInput_le_budget (P : Prover) (rounds : ℕ) : (A.terminalInput P rounds).length ≤ A.inputBudget P rounds := by
  have hStage := A.stageInput_le_budget P rounds rounds le_rfl
  have he : (A.stageInput P rounds).length = (tuple (n := recordWidth P header) [literal (unary A.messageCap)]).length+2*(A.terminalInput P rounds).length+1 := by
    change (tuple ([literal (unary A.messageCap)]++[A.terminalInput P rounds])).length = _
    rw [tupleTemplate_append,List.length_append,tupleTemplate_single_length (A.terminalInput P rounds)]
    omega
  omega

theorem terminalInput_route (P : Prover) (block rounds : ℕ) :
    liftSyntheticTemplate (recordSource P header block) (A.terminalInput P rounds) =
      rspProtectedSyntheticRequestTemplate A.common A.later A.row (A.measuredTape P block) A.padding
        (A.bellTape P block) ((fullReportTape P header block).clippedReplyTailTemplate rounds A.messageCap) := by
  simp only [terminalInput,liftTemplate_request,liftTemplate_comp,liftTemplate_replyTail,measuredTape,bellTape,headerTape,fullReportTape]

/-- The immutable header, bounded report bank, and one work interval per
present round give the exact polynomial wire allocation. -/
theorem scheduledSuffix_tape_le (P : Prover) (rounds block : ℕ) (hRounds : P.steps.length ≤ rounds) :
    tapeWidth P header block ≤ header+P.size+(rounds+1)*block := by
  have hReports := replyPrefix_le_size P P.steps.length
  have hWork := Nat.mul_le_mul_right block (Nat.succ_le_succ hRounds)
  change (P.steps.length+1)*block ≤ (rounds+1)*block at hWork
  unfold tapeWidth recordWidth
  omega

end SyntheticSuffixData
end QSampVerif.HNTest
