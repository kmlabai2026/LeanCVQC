import Theorems.Lem_QSampVerif_ProtocolSelectedLeafPlacement
import Theorems.Lem_QSampVerif_NativeDistillationTreeEval

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Distillation HonestSourceEval UnaryTupleArithmetic

/-- The per-block orientation of the Section 7 distillation circuit. The
Hadamard pair uses opposite orientations on its two endpoints. Every bare
CNOT gadget endpoint uses the same orientation on both physical tracks. -/
def PreparationTreeKind.distillationBlockOrientation (k : PreparationTreeKind) (i : Fin k.logicalWires) : Bool :=
  match k with
  | .plus => true
  | .hadamard => decide (i.val = 1)
  | _ => false

def PreparationTreeKind.distillationOrientation (k : PreparationTreeKind) (v : ℕ) (i : Fin (k.resourceRows v)) : Bool :=
  k.distillationBlockOrientation
    ((finProdFinEquiv : Fin k.logicalWires × Fin (3*7^v) ≃ Fin (k.resourceRows v)).symm i).1

private theorem distillationBlockWord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ k : PreparationTreeKind, f k.code = tup (List.ofFn fun j => [k.distillationBlockOrientation j]) := by
  let advance (q : Fin 8) (b : Bool) : Fin 8 := ⟨(2*q.val+b.toNat)%8,Nat.mod_lt _ (by decide)⟩
  let kinds : Fin 8 → PreparationTreeKind := ![.zero,.plus,.hadamard,.cnotPair,.ccz,.zero,.zero,.zero]
  let emit (q : Fin 8) := tup (List.ofFn fun j => [(kinds q).distillationBlockOrientation j])
  exact ⟨fun w => emit (w.foldl advance 0),FiniteStateReadout.polytime advance emit 0,fun k => by cases k <;> rfl⟩

/-- Compile the public reversed-control flags in the actual flattened
resource coordinate order. No permutation or pad enters this program. -/
theorem distillationOrientation_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ v (k : PreparationTreeKind), f (tup [unary (7^v),k.code]) =
      tup (List.ofFn fun i => [k.distillationOrientation v i]) := by
  obtain ⟨flags,hFlags,hf⟩ := distillationBlockWord_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨resource,hResource,hr⟩ := preparationResourceRows_polytime
  obtain ⟨block,hBlock,hq⟩ := UnaryVariableDivision.div (argument (1 : Fin 2)) (mul (constant 3) (argument 0))
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let width := pair 0 ∘ pair 0
  let kind := pair 1 ∘ pair 0
  let address (w : Str) := block (tup [width w,pair 1 w])
  have hAddress : PolyTimeComputable address := hBlock.comp (((hPair 0).comp (hPair 0)).tup2 (hPair 1))
  let pick (w : Str) := lookup (tup [address w,flags (kind w)])
  have hPick : PolyTimeComputable pick := hLookup.comp (hAddress.tup2 (hFlags.comp ((hPair 1).comp (hPair 0))))
  let emit := selfDelim ∘ pick
  have hEmit : PolyTimeComputable emit := StringTransducers.selfDelim_polytime.comp hPick
  obtain ⟨loop,hLoop,h⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  let same := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hSame : PolyTimeComputable same := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [same w,resource w]),hLoop.comp (hSame.tup2 hResource),?_⟩
  intro v k
  let request := tup [unary (7^v),k.code]
  let choices := List.ofFn fun j => [k.distillationBlockOrientation j]
  have hSame' : same request = request := by simp [same,StringTransducers.rewriteBits]
  have hResource' : resource request = unary (k.resourceRows v) := hr v k
  have ht (i : Fin (k.resourceRows v)) :
      emit (tup [request,unary i.val]) = selfDelim [k.distillationOrientation v i] := by
    let w := tup [request,unary i.val]
    let idx := ((finProdFinEquiv : Fin k.logicalWires × Fin (3*7^v) ≃ Fin (k.resourceRows v)).symm i).1
    have h0 : pair 0 w = request := hP 0 ![request,unary i.val]
    have h1 : pair 1 w = unary i.val := hP 1 ![request,unary i.val]
    have hk : kind w = k.code := (congrArg (pair 1) h0).trans (hP 1 ![unary (7^v),k.code])
    have hWidth : width w = unary (7^v) := (congrArg (pair 0) h0).trans (hP 0 ![unary (7^v),k.code])
    have hAddress' : address w = unary idx.val := by
      change block (tup [width w,pair 1 w]) = _
      rw [hWidth,h1]
      exact hq ![7^v,i.val]
    change selfDelim (lookup (tup [address w,flags (kind w)])) = _
    rw [hAddress',hk,hf,hl _ _ (by simp [idx]),List.getElem_ofFn]
    rfl
  change loop (tup [same request,resource request]) = _
  rw [hSame',hResource',h,← TicketRows.finRange_values,List.flatMap_map]
  change (List.finRange (k.resourceRows v)).flatMap (fun i => emit (tup [request,unary i.val])) = _
  rw [List.flatMap_congr (fun i _ => ht i)]
  simp only [tup,List.ofFn_eq_map,List.flatMap_map]

namespace PreparationLeafPlacement

variable {k : PreparationTreeKind} {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
    (L : PreparationLeafPlacement k v base ambient sourceRounds plans)

/-- A four-ary run indexes the original selected bank by its exact number
of leaves. The conversion only changes the proof of the index bound. -/
noncomputable def fourPlacement {depth : ℕ} (hLeaves : L.selected.length = 4^depth) :
    Fin (4^depth) × Fin (k.resourceRows v) ↪ Fin ambient where
  toFun q := L.placement (Fin.cast hLeaves.symm q.1,q.2)
  inj' := by
    intro a b h
    have he := L.placement.injective h
    have he₁ : Fin.cast hLeaves.symm a.1 = Fin.cast hLeaves.symm b.1 :=
      congrArg (fun p : Fin L.selected.length × Fin (k.resourceRows v) => p.1) he
    have he₂ : a.2 = b.2 := congrArg (fun p : Fin L.selected.length × Fin (k.resourceRows v) => p.2) he
    exact Prod.ext (Fin.cast_injective hLeaves.symm he₁) he₂

private theorem wireRecords_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {k : PreparationTreeKind} {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
      (L : PreparationLeafPlacement k v base ambient sourceRounds plans) (keys : List Str),
      let bank := preparationSelectedRunBank k v base L.first (mbqcVerifierCopies 0 0 sourceRounds plans) keys L.selected
      f (tup bank) = tup (List.ofFn fun j : Fin L.selected.length =>
        wireList (List.ofFn fun r : Fin (k.resourceRows v) => L.placement (j,r))) := by
  obtain ⟨wires,hWires,hw⟩ := tupField_polytime (0 : Fin 2)
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime
    (StringTransducers.selfDelim_polytime.comp hWires)
  refine ⟨f,hf,?_⟩
  intro k v base ambient sourceRounds plans L keys bank
  have hLen : bank.length = L.selected.length := by simp only [bank,preparationSelectedRunBank,List.length_map]
  rw [h]
  let value (j : Fin L.selected.length) := wireList (List.ofFn fun r : Fin (k.resourceRows v) => L.placement (j,r))
  have hTable : bank.map wires = List.ofFn value := by
    apply List.ext_getElem
    · rw [List.length_map,List.length_ofFn,hLen]
    · intro i hi hj
      let j : Fin L.selected.length := ⟨i,by simpa only [List.length_ofFn] using hj⟩
      let copies := mbqcVerifierCopies 0 0 sourceRounds plans
      let firstKey := mbqcTerminalKeyIndex copies (L.copyIndex j).val 0
      let keyWord := tup ((keys.drop firstKey).take (k.resourceRows v))
      rw [List.getElem_map,List.getElem_ofFn]
      have hRecord : bank[i]'(by simpa only [List.length_map] using hi) = tup [value j,keyWord] := L.record_eq keys j
      rw [hRecord]
      exact hw ![value j,keyWord]
  change bank.flatMap (selfDelim ∘ wires) = tup (List.ofFn value)
  rw [← show (bank.map wires).flatMap selfDelim = bank.flatMap (selfDelim ∘ wires) from List.flatMap_map wires selfDelim bank, hTable]
  rfl

/-- Drop the private key fields and construct the exact public circuit
compiler input from the recorded preparation handoff for a single run. -/
theorem distillationTreeInput_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {k : PreparationTreeKind} {v base ambient sourceRounds depth : ℕ} {plans : List MBQCCopyPlan}
      (L : PreparationLeafPlacement k v base ambient sourceRounds plans) (keys : List Str)
      (hLeaves : L.selected.length = 4^depth),
      let bank := preparationSelectedRunBank k v base L.first (mbqcVerifierCopies 0 0 sourceRounds plans) keys L.selected
      f (tup [unary ambient,tup [unary (7^v),k.code],tup bank]) =
        distillationTreeEvalInput (k.distillationOrientation v) (L.fourPlacement hLeaves) := by
  obtain ⟨wires,hWires,hw⟩ := wireRecords_polytime
  obtain ⟨orientation,hOrientation,ho⟩ := distillationOrientation_polytime
  obtain ⟨width,hWidth,hn⟩ := preparationResourceRows_polytime
  obtain ⟨count,hCount,hc⟩ := NativeProgramEncoding.count_rows_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let fields : List (Str → Str) := [field 0,width ∘ field 1,count ∘ field 2,orientation ∘ field 1,wires ∘ field 2]
  refine ⟨fun w => tup (fields.map fun f => f w),tuple_polytime fields ?_,?_⟩
  · intro f hf
    simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hWidth.comp (hField 1)
    · exact hCount.comp (hField 2)
    · exact hOrientation.comp (hField 1)
    · exact hWires.comp (hField 2)
  intro k v base ambient sourceRounds depth plans L keys hLeaves bank
  let params := tup [unary (7^v),k.code]
  let w := tup [unary ambient,params,tup bank]
  have h0 : field 0 w = unary ambient := hF 0 ![unary ambient,params,tup bank]
  have h1 : field 1 w = params := hF 1 ![unary ambient,params,tup bank]
  have h2 : field 2 w = tup bank := hF 2 ![unary ambient,params,tup bank]
  change tup [field 0 w,width (field 1 w),count (field 2 w),orientation (field 1 w),wires (field 2 w)] = _
  rw [h0,h1,h2,hn,hc,ho,hw L keys]
  have hLen : bank.length = 4^depth := by
    simpa only [bank,preparationSelectedRunBank,List.length_map] using hLeaves
  have hWireTable :
      List.ofFn (fun j : Fin L.selected.length =>
        wireList (List.ofFn fun r : Fin (k.resourceRows v) => L.placement (j,r))) =
      List.ofFn (fun j : Fin (4^depth) =>
        wireList (List.ofFn fun r : Fin (k.resourceRows v) => L.fourPlacement hLeaves (j,r))) := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using hLeaves
    · intro i hi hj
      rw [List.getElem_ofFn,List.getElem_ofFn]
      rfl
  rw [hLen,hWireTable]
  rfl

/-- From the accepted preparation's record, build every padded quantum
command for the same ordered physical leaves. -/
theorem distillationTreePrograms_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {k : PreparationTreeKind} {v base ambient sourceRounds depth : ℕ} {plans : List MBQCCopyPlan}
      (L : PreparationLeafPlacement k v base ambient sourceRounds plans) (keys : List Str)
      (hLeaves : L.selected.length = 4^depth) (gates reports : ℕ),
      6*k.resourceRows v ≤ gates → 3*k.resourceRows v ≤ reports →
      let bank := preparationSelectedRunBank k v base L.first (mbqcVerifierCopies 0 0 sourceRounds plans) keys L.selected
      f (tup [unary gates,unary reports,tup [unary ambient,tup [unary (7^v),k.code],tup bank]]) =
        tup ((fourTreeNodeOrder depth).map fun node =>
          node.program (k.distillationOrientation v) (L.fourPlacement hLeaves) gates reports) := by
  obtain ⟨layout,hLayout,hl⟩ := distillationTreeInput_polytime
  obtain ⟨program,hProgram,hp⟩ := nativeDistillationTreeEvalPrograms_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let args (w : Str) := tup [field 0 w,field 1 w,layout (field 2 w)]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 0,field 1,layout ∘ field 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hLayout.comp (hField 2)
  refine ⟨program ∘ args,hProgram.comp hArgs,?_⟩
  intro k v base ambient sourceRounds depth plans L keys hLeaves gates reports hG hR bank
  let input := tup [unary ambient,tup [unary (7^v),k.code],tup bank]
  let w := tup [unary gates,unary reports,input]
  have hAt (j : Fin 3) : field j w = (![unary gates,unary reports,input] : Fin 3 → Str) j :=
    hF j ![unary gates,unary reports,input]
  change program (tup [field 0 w,field 1 w,layout (field 2 w)]) = _
  rw [show field 0 w = unary gates from hAt 0,show field 1 w = unary reports from hAt 1,
    show field 2 w = input from hAt 2,hl L keys hLeaves]
  exact hp _ _ gates reports hG hR

end PreparationLeafPlacement

end QSampVerif
