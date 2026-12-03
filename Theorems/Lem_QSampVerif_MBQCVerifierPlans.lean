import Theorems.Lem_QSampVerif_MBQCCopyModes
import Theorems.Lem_QSampVerif_MBQCLayouts
import Theorems.Lem_QSampVerif_MBQCSweepDispatch

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic HNTest

def MBQCCopyPlan.dimensions (p : MBQCCopyPlan) : MBQCDimensions := (p.shape.rows,p.shape.columns)

def mbqcVerifierCopies (v m start : ℕ) (plans : List MBQCCopyPlan) : List MBQCVerifierCopy :=
  List.ofFn fun i : Fin plans.length =>
    let plan := plans[i]
    let earlier := (plans.take i.val).map MBQCCopyPlan.dimensions
    let area := (earlier.map MBQCDimensions.vertices).sum
    let spent := (earlier.map MBQCDimensions.edgeRounds).sum
    ⟨⟨plan.shape.rows,plan.shape.columns,v+area,m+area,start+spent⟩,plan.choice⟩

@[simp] theorem mbqcVerifierCopies_length (v m start : ℕ) (plans : List MBQCCopyPlan) :
    (mbqcVerifierCopies v m start plans).length = plans.length := by simp [mbqcVerifierCopies]

theorem mbqcVerifierCopies_at (v m start : ℕ) (plans : List MBQCCopyPlan) (i : ℕ) (hi : i < plans.length) :
    let p := plans[i]
    let earlier := (plans.take i).map MBQCCopyPlan.dimensions
    let area := (earlier.map MBQCDimensions.vertices).sum
    let spent := (earlier.map MBQCDimensions.edgeRounds).sum
    (mbqcVerifierCopies v m start plans)[i]'(by simpa only [mbqcVerifierCopies_length] using hi) =
      ⟨⟨p.shape.rows,p.shape.columns,v+area,m+area,start+spent⟩,p.choice⟩ := by
  simp only [mbqcVerifierCopies,List.getElem_ofFn]
  rfl

private theorem copyPlanHeader_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ p : MBQCCopyPlan, f p.encode = tup [p.dimensions.code,[p.choice.isReal]] := by
  choose part hPart hP using (fun j : Fin 2 => tupField_polytime j)
  let shape := part 0
  let inner := part 0 ∘ shape
  let rows := part 1 ∘ inner
  let cols := part 1 ∘ shape
  let color := part 0 ∘ inner
  have hInner : PolyTimeComputable inner := (hPart 0).comp (hPart 0)
  have hRows : PolyTimeComputable rows := (hPart 1).comp hInner
  have hCols : PolyTimeComputable cols := (hPart 1).comp (hPart 0)
  have hColor : PolyTimeComputable color := (hPart 0).comp hInner
  let flag (w : Str) := [!(w.getD 0 false)]
  obtain ⟨bit,hBit,hb⟩ := FiniteStateReadout.bounded_polytime 2 flag
  refine ⟨fun w => tup [tup [rows w,cols w],bit (color w)],(hRows.tup2 hCols).tup2 (hBit.comp hColor),?_⟩
  intro p
  let w := p.encode
  let shapeHead := tup [RSPCopyShape.colorBits p.shape.trapColor,unary p.shape.rows]
  let angle := tup (p.angles.map fun a => List.ofFn (MBQCPadWord.phaseBits a))
  have hShape : shape w = p.shape.encode := hP 0 ![p.shape.encode,angle]
  have hInnerEq : inner w = shapeHead := by
    change part 0 (shape w) = _
    rw [hShape]
    exact hP 0 ![shapeHead,unary p.shape.columns]
  have hRow : rows w = unary p.shape.rows := by
    change part 1 (inner w) = _
    rw [hInnerEq]
    exact hP 1 ![RSPCopyShape.colorBits p.shape.trapColor,unary p.shape.rows]
  have hCol : cols w = unary p.shape.columns := by
    change part 1 (shape w) = _
    rw [hShape]
    exact hP 1 ![shapeHead,unary p.shape.columns]
  have hColorEq : color w = RSPCopyShape.colorBits p.shape.trapColor := by
    change part 0 (inner w) = _
    rw [hInnerEq]
    exact hP 0 ![RSPCopyShape.colorBits p.shape.trapColor,unary p.shape.rows]
  change tup [tup [rows w,cols w],bit (color w)] = _
  rw [hRow,hCol,hColorEq,hb _ (by cases p.shape.trapColor <;> rfl)]
  cases h : p.shape.trapColor <;> simp [flag,MBQCCopyPlan.dimensions,MBQCDimensions.code,RSPCopyShape.colorBits,
    MBQCCopyPlan.choice,MBQCCopyChoice.isReal,h] <;> rfl

private theorem copyPlanHeaders_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ plans : List MBQCCopyPlan, f (tup (plans.map MBQCCopyPlan.encode)) =
      tup (plans.map fun p => tup [p.dimensions.code,[p.choice.isReal]]) := by
  obtain ⟨header,hHeader,hh⟩ := copyPlanHeader_polytime
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime (StringTransducers.selfDelim_polytime.comp hHeader)
  refine ⟨f,hf,fun plans => ?_⟩
  rw [h,List.flatMap_map]
  simp only [Function.comp_apply,hh]
  simp only [tup,List.flatMap_map]

private theorem copyHeaderDimensions_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ plans : List MBQCCopyPlan,
      f (tup (plans.map fun p => tup [p.dimensions.code,[p.choice.isReal]])) =
        tup (plans.map fun p => p.dimensions.code) := by
  obtain ⟨head,hHead,hh⟩ := tupField_polytime (0 : Fin 2)
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime (StringTransducers.selfDelim_polytime.comp hHead)
  refine ⟨f,hf,fun plans => ?_⟩
  rw [h,List.flatMap_map]
  have he (p : MBQCCopyPlan) : head (tup [p.dimensions.code,[p.choice.isReal]]) = p.dimensions.code :=
    hh ![p.dimensions.code,[p.choice.isReal]]
  simp only [Function.comp_apply,he]
  simp only [tup,List.flatMap_map]

/-- Generate the private verifier's copy table from its preparation plans.
Each row carries the exact retained vertex, mask, and transcript offsets. -/
theorem mbqcVerifierCopies_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (v m start : ℕ) (plans : List MBQCCopyPlan),
      f (tup [unary v,unary m,unary start,tup (plans.map MBQCCopyPlan.encode)]) =
        tup ((mbqcVerifierCopies v m start plans).map MBQCVerifierCopy.code) := by
  obtain ⟨clean,hClean,hc⟩ := copyPlanHeaders_polytime
  obtain ⟨dims,hDims,hd⟩ := copyHeaderDimensions_polytime
  obtain ⟨first,hFirst,hf⟩ := tuplePrefix_polytime
  obtain ⟨counts,hCounts,hct⟩ := mbqcCopyTotals_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  choose base hBase hB using (fun j : Fin 4 => tupField_polytime j)
  let context (j : Fin 4) := base j ∘ field 0
  have hContext (j : Fin 4) : PolyTimeComputable (context j) := (hBase j).comp (hField 0)
  let takeEarlier (w : Str) := first (tup [context 3 w,field 1 w])
  have hEarlier : PolyTimeComputable takeEarlier := hFirst.comp ((hContext 3).tup2 (hField 1))
  let earlier := counts ∘ dims ∘ takeEarlier
  have hEarlierCounts : PolyTimeComputable earlier := hCounts.comp (hDims.comp hEarlier)
  let spent (j : Fin 4) := base j ∘ earlier
  have hSpent (j : Fin 4) : PolyTimeComputable (spent j) := (hBase j).comp hEarlierCounts
  let item (w : Str) := lookup (tup [field 1 w,context 3 w])
  have hItem : PolyTimeComputable item := hLookup.comp ((hField 1).tup2 (hContext 3))
  let record (j : Fin 2) := field j ∘ item
  have hRecord (j : Fin 2) : PolyTimeComputable (record j) := (hField j).comp hItem
  let offset (baseField spentField : Fin 4) (w : Str) := selfDelim (context baseField w ++ spent spentField w)
  have hOffset (baseField spentField : Fin 4) : PolyTimeComputable (offset baseField spentField) :=
    StringTransducers.selfDelim_polytime.comp ((hContext baseField).append (hSpent spentField))
  let parameters (w : Str) := record 0 w ++ offset 0 0 w ++ offset 1 0 w ++ offset 2 1 w
  have hParameters : PolyTimeComputable parameters := (((hRecord 0).append (hOffset 0 0)).append (hOffset 1 0)).append (hOffset 2 1)
  let job (w : Str) := selfDelim (tup [parameters w,record 1 w])
  have hJob : PolyTimeComputable job := StringTransducers.selfDelim_polytime.comp (hParameters.tup2 (hRecord 1))
  obtain ⟨emit,hEmit,he⟩ := NativeTemplateStream.indexedRows_polytime hJob
  let one := StringTransducers.rewriteBits [true] [] (fun _ => [])
  have hOne : PolyTimeComputable one := StringTransducers.rewriteBits_polytime ..
  obtain ⟨card,hCard,hn⟩ := StackMachineComposition.TupleMap.map_polytime hOne
  let packed (w : Str) := tup [base 0 w,base 1 w,base 2 w,clean (base 3 w)]
  have hPacked : PolyTimeComputable packed := by
    apply tuple_polytime [base 0,base 1,base 2,clean ∘ base 3]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hBase 0
    · exact hBase 1
    · exact hBase 2
    · exact hClean.comp (hBase 3)
  let reset (w : Str) := tup [packed w,card (base 3 w)]
  have hReset : PolyTimeComputable reset := hPacked.tup2 (hCard.comp (hBase 3))
  refine ⟨emit ∘ reset,hEmit.comp hReset,?_⟩
  intro v m start plans
  let args : Fin 4 → Str := ![unary v,unary m,unary start,tup (plans.map MBQCCopyPlan.encode)]
  let w := tup (List.ofFn args)
  let words := plans.map fun p => tup [p.dimensions.code,[p.choice.isReal]]
  let head := tup [unary v,unary m,unary start,tup words]
  have hA (j : Fin 4) : base j w = args j := hB j args
  have hPackedEq : packed w = head := by
    dsimp only [packed]
    rw [hA 0,hA 1,hA 2,hA 3]
    change tup [unary v,unary m,unary start,clean (tup (plans.map MBQCCopyPlan.encode))] = _
    rw [hc]
  have hCardEq (xs : List Str) : card (tup xs) = unary xs.length := by
    rw [hn]
    induction xs with
    | nil => rfl
    | cons s xs ih => simp [one,StringTransducers.rewriteBits,unary,List.replicate_succ,ih]
  have hN : card (base 3 w) = unary plans.length := by
    rw [hA 3]
    change card (tup (plans.map MBQCCopyPlan.encode)) = _
    rw [hCardEq,List.length_map]
  have hRow (i : ℕ) (hi : i < plans.length) : job (tup [head,unary i]) =
      selfDelim ((mbqcVerifierCopies v m start plans).getD i ⟨⟨0,0,0,0,0⟩,.trap false⟩).code := by
    let vertex := plans[i]
    let u := tup [head,unary i]
    let before := (plans.take i).map MBQCCopyPlan.dimensions
    let k := (before.map MBQCDimensions.vertices).sum
    let r := (before.map MBQCDimensions.edgeRounds).sum
    have hHead : field 0 u = head := hF 0 ![head,unary i]
    have hI : field 1 u = unary i := hF 1 ![head,unary i]
    have hContext' (j : Fin 4) : context j u = (![unary v,unary m,unary start,tup words] : Fin 4 → Str) j := by
      change base j (field 0 u) = _
      rw [hHead]
      exact hB j ![unary v,unary m,unary start,tup words]
    have hWords : context 3 u = tup words := hContext' 3
    have hLen : i < words.length := by simpa only [words,List.length_map] using hi
    have hItemEq : item u = tup [vertex.dimensions.code,[vertex.choice.isReal]] := by
      dsimp only [item]
      rw [hI,hWords,hl _ _ hLen]
      change (plans.map (fun p => tup [p.dimensions.code,[p.choice.isReal]]))[i] = _
      rw [List.getElem_map]
    have hRecordEq (j : Fin 2) : record j u = (![vertex.dimensions.code,[vertex.choice.isReal]] : Fin 2 → Str) j := by
      change field j (item u) = _
      rw [hItemEq]
      exact hF j ![vertex.dimensions.code,[vertex.choice.isReal]]
    have hBefore : takeEarlier u = tup ((plans.take i).map fun p => tup [p.dimensions.code,[p.choice.isReal]]) := by
      dsimp only [takeEarlier]
      rw [hI,hWords,hf _ _ hLen.le]
      change tup ((plans.map (fun p => tup [p.dimensions.code,[p.choice.isReal]])).take i) = _
      rw [← List.map_take]
    have hTotals : earlier u = tup [unary k,unary r,unary ((before.map MBQCDimensions.terminalRounds).sum),
        unary ((before.map MBQCDimensions.coreWidth).sum)] := by
      change counts (dims (takeEarlier u)) = _
      rw [hBefore,hd _]
      simpa only [k,r,before,List.map_map,Function.comp_def] using hct before
    have hSpentEq (j : Fin 4) : spent j u = (![unary k,unary r,unary ((before.map MBQCDimensions.terminalRounds).sum),
        unary ((before.map MBQCDimensions.coreWidth).sum)] : Fin 4 → Str) j := by
      change base j (earlier u) = _
      rw [hTotals]
      exact hB j ![unary k,unary r,unary ((before.map MBQCDimensions.terminalRounds).sum),unary ((before.map MBQCDimensions.coreWidth).sum)]
    have hi' : i < (mbqcVerifierCopies v m start plans).length := by simpa only [mbqcVerifierCopies_length] using hi
    change selfDelim (tup [parameters u,record 1 u]) = _
    rw [List.getD_eq_getElem _ _ hi']
    have hp : parameters u = input (![vertex.shape.rows,vertex.shape.columns,v+k,m+k,start+r] : Fin 5 → ℕ) := by
      dsimp only [parameters,offset]
      rw [hRecordEq 0,hContext' 0,hContext' 1,hContext' 2,hSpentEq 0,hSpentEq 1]
      change vertex.dimensions.code ++ selfDelim (unary v ++ unary k) ++ selfDelim (unary m ++ unary k) ++
        selfDelim (unary start ++ unary r) = _
      have un (a b : ℕ) : unary a ++ unary b = unary (a+b) := (List.replicate_add a b true).symm
      rw [un,un,un]
      simp [MBQCCopyPlan.dimensions,MBQCDimensions.code,input,tup,List.append_assoc]
    rw [hp,show record 1 u = [vertex.choice.isReal] from hRecordEq 1]
    rw [mbqcVerifierCopies_at _ _ _ _ _ hi]
    rfl
  change emit (tup [packed w,card (base 3 w)]) = _
  rw [hPackedEq,hN,he]
  rw [List.flatMap_congr (fun i hi => hRow i (List.mem_range.mp hi))]
  let copies := mbqcVerifierCopies v m start plans
  let fallback : MBQCVerifierCopy := ⟨⟨0,0,0,0,0⟩,.trap false⟩
  have hList : (List.range plans.length).map (fun i => (copies.getD i fallback).code) = copies.map MBQCVerifierCopy.code := by
    apply List.ext_getElem
    · simp [copies]
    · intro i _ hi
      have hFit : i < copies.length := by simpa only [List.length_map] using hi
      rw [List.getElem_map,List.getElem_range,List.getElem_map,List.getD_eq_getElem _ _ hFit]
  calc
    _ = tup ((List.range plans.length).map (fun i => (copies.getD i fallback).code)) := by simp only [tup,List.flatMap_map,copies,fallback]
    _ = _ := congrArg tup hList

end QSampVerif
