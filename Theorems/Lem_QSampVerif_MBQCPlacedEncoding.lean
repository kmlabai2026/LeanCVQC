import Theorems.Lem_QSampVerif_MBQCPlacedSchedule
import Theorems.Lem_QSampVerif_VerifierPrefixView

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval NativeRoundSerializer UnaryTupleArithmetic

def mbqcBankJobCode (d : MBQCDimensions) (data work : ℕ) : Str := input (![d.1,d.2,data,work] : Fin 4 → ℕ)

def mbqcBankJobs (data work : ℕ) : List MBQCDimensions → List Str
  | [] => []
  | d :: ds => mbqcBankJobCode d data work :: mbqcBankJobs (data+d.vertices) (work+d.vertices*7) ds

theorem mbqcBankJobs_length (data work : ℕ) (ds : List MBQCDimensions) : (mbqcBankJobs data work ds).length = ds.length := by
  induction ds generalizing data work with
  | nil => rfl
  | cons d ds ih => simp [mbqcBankJobs,ih]

theorem mbqcBankJobs_at (data work : ℕ) (ds : List MBQCDimensions) (i : ℕ) (hi : i < ds.length) :
    (mbqcBankJobs data work ds)[i]'(by simpa only [mbqcBankJobs_length] using hi) =
      mbqcBankJobCode ds[i] (data + mbqcVertexCount (ds.take i)) (work + mbqcVertexCount (ds.take i)*7) := by
  induction ds generalizing data work i with
  | nil => simp at hi
  | cons d ds ih =>
    cases i with
    | zero => simp [mbqcBankJobs,mbqcVertexCount]
    | succ i =>
      have hi' : i < ds.length := Nat.lt_of_succ_lt_succ hi
      simp only [mbqcBankJobs,List.take_succ_cons,List.getElem_cons_succ,mbqcVertexCount_cons,Nat.add_mul]
      rw [ih _ _ _ hi']
      simp only [Nat.add_assoc]

/-- Produce one native bank record per public copy. Each record uses the
exact area of the earlier copies to position that copy's data and work. -/
theorem mbqcBankJobs_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (data work : ℕ) (ds : List MBQCDimensions),
      f (tup [unary data,unary work,tup (ds.map MBQCDimensions.code)]) = tup (mbqcBankJobs data work ds) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨take,hTake,ht⟩ := tuplePrefix_polytime
  obtain ⟨totals,hTotals,hTotal⟩ := mbqcCopyTotals_polytime
  obtain ⟨getVertex,hGetVertex,hV⟩ := tupField_polytime (0 : Fin 4)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  choose base hBase hB using (fun j : Fin 3 => tupField_polytime j)
  let item (j : Fin 3) := base j ∘ field 0
  have hItem (j : Fin 3) : PolyTimeComputable (item j) := (hBase j).comp (hField 0)
  let dimensions (w : Str) := lookup (tup [field 1 w,item 2 w])
  have hDimensions : PolyTimeComputable dimensions := hLookup.comp ((hField 1).tup2 (hItem 2))
  let earlier (w : Str) := take (tup [item 2 w,field 1 w])
  have hEarlier : PolyTimeComputable earlier := hTake.comp ((hItem 2).tup2 (hField 1))
  let area := getVertex ∘ totals ∘ earlier
  have hArea : PolyTimeComputable area := hGetVertex.comp (hTotals.comp hEarlier)
  let seven := StringTransducers.rewriteBits [] [] (fun _ => unary 7)
  have hSeven : PolyTimeComputable seven := StringTransducers.rewriteBits_polytime ..
  let dataAt (w : Str) := selfDelim (item 0 w ++ area w)
  let workAt (w : Str) := selfDelim (item 1 w ++ seven (area w))
  have hData : PolyTimeComputable dataAt := StringTransducers.selfDelim_polytime.comp ((hItem 0).append hArea)
  have hWork : PolyTimeComputable workAt := StringTransducers.selfDelim_polytime.comp ((hItem 1).append (hSeven.comp hArea))
  let job (w : Str) := selfDelim (dimensions w ++ dataAt w ++ workAt w)
  have hJob : PolyTimeComputable job := StringTransducers.selfDelim_polytime.comp ((hDimensions.append hData).append hWork)
  obtain ⟨emit,hEmit,he⟩ := NativeTemplateStream.indexedRows_polytime hJob
  let one := StringTransducers.rewriteBits [true] [] (fun _ => [])
  have hOne : PolyTimeComputable one := StringTransducers.rewriteBits_polytime ..
  obtain ⟨count,hCount,hc⟩ := StackMachineComposition.TupleMap.map_polytime hOne
  let full := count ∘ base 2
  have hFull : PolyTimeComputable full := hCount.comp (hBase 2)
  have hId : PolyTimeComputable (id : Str → Str) := by
    have hEq : StringTransducers.rewriteBits [] [] (fun b => [b]) = id := by
      funext w
      simp [StringTransducers.rewriteBits]
    exact hEq ▸ StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => emit (tup [w,full w]),hEmit.comp (hId.tup2 hFull),?_⟩
  intro data work ds
  let codes := ds.map MBQCDimensions.code
  let head := tup [unary data,unary work,tup codes]
  have hCountEq (codes : List Str) : (codes.flatMap one) = unary codes.length := by
    induction codes with
    | nil => rfl
    | cons c cs ih => simp [one,StringTransducers.rewriteBits,ih,unary,List.replicate_succ]
  have hFullEq : full head = unary ds.length := by
    change count (base 2 head) = _
    rw [show base 2 head = tup codes from hB 2 ![unary data,unary work,tup codes],hc,hCountEq]
    simp [codes]
  have hSevenEq (n : ℕ) : seven (unary n) = unary (n*7) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change seven (List.replicate (n+1) true) = unary ((n+1)*7)
      rw [List.replicate_succ,Nat.succ_mul]
      change unary 7 ++ seven (unary n) = _
      rw [ih]
      exact (List.replicate_add 7 (n*7) true).symm.trans (congrArg unary (Nat.add_comm _ _))
  have hJobEq (i : ℕ) (hi : i < ds.length) :
      job (tup [head,unary i]) = selfDelim ((mbqcBankJobs data work ds).getD i []) := by
    let w := tup [head,unary i]
    have hHead : field 0 w = head := hF 0 ![head,unary i]
    have hIdx : field 1 w = unary i := hF 1 ![head,unary i]
    have hItems (j : Fin 3) : item j w = (![unary data,unary work,tup codes] : Fin 3 → Str) j := by
      change base j (field 0 w) = _
      rw [hHead]
      exact hB j ![unary data,unary work,tup codes]
    have hi' : i < codes.length := by simpa only [codes,List.length_map] using hi
    have hDim : dimensions w = ds[i].code := by
      change lookup (tup [field 1 w,item 2 w]) = _
      rw [hIdx,show item 2 w = tup codes from hItems 2,hl _ _ hi']
      change (ds.map MBQCDimensions.code)[i] = _
      rw [List.getElem_map]
    have hEarlierEq : earlier w = tup ((ds.take i).map MBQCDimensions.code) := by
      change take (tup [item 2 w,field 1 w]) = _
      rw [hIdx,show item 2 w = tup codes from hItems 2,ht _ _ hi'.le]
      simp only [codes,List.map_take]
    have hTotalEq : area w = unary (mbqcVertexCount (ds.take i)) := by
      change getVertex (totals (earlier w)) = _
      rw [hEarlierEq,hTotal]
      exact hV ![unary (mbqcVertexCount (ds.take i)),unary (((ds.take i).map MBQCDimensions.edgeRounds).sum),
        unary (((ds.take i).map MBQCDimensions.terminalRounds).sum),unary (((ds.take i).map MBQCDimensions.coreWidth).sum)]
    have hj : i < (mbqcBankJobs data work ds).length := by simpa only [mbqcBankJobs_length] using hi
    change selfDelim (dimensions w ++ selfDelim (item 0 w ++ area w) ++ selfDelim (item 1 w ++ seven (area w))) = _
    rw [hDim,hTotalEq,show item 0 w = unary data from hItems 0,show item 1 w = unary work from hItems 1,
      hSevenEq,List.getD_eq_getElem _ _ hj,mbqcBankJobs_at _ _ _ _ hi]
    rw [show unary data ++ unary (mbqcVertexCount (ds.take i)) = unary (data+mbqcVertexCount (ds.take i)) from
      (List.replicate_add _ _ true).symm,show unary work ++ unary (mbqcVertexCount (ds.take i)*7) =
        unary (work+mbqcVertexCount (ds.take i)*7) from (List.replicate_add _ _ true).symm]
    simp [mbqcBankJobCode,MBQCDimensions.code,input,tup,List.append_assoc]
  change emit (tup [head,full head]) = _
  rw [hFullEq,he]
  rw [List.flatMap_congr (fun i hi => hJobEq i (List.mem_range.mp hi))]
  have hList : (List.range ds.length).map (fun i => (mbqcBankJobs data work ds).getD i []) = mbqcBankJobs data work ds := by
    apply List.ext_getElem
    · simp [mbqcBankJobs_length]
    · intro i _ hi
      rw [List.getElem_map,List.getElem_range,List.getD_eq_getElem _ _ hi]
  calc
    _ = tup ((List.range ds.length).map (fun i => (mbqcBankJobs data work ds).getD i [])) := by
      simp only [tup,List.flatMap_map]
    _ = _ := congrArg tup hList

private theorem mbqcOneBank_polytime : ∃ sweep finish : Str → Str, PolyTimeComputable sweep ∧ PolyTimeComputable finish ∧
    ∀ (d : MBQCDimensions) (data work n : ℕ) (hData : data+d.vertices ≤ work) (hWork : work+d.vertices*7 ≤ n),
      let grid := MBQCQuantumGrid.affine d.1 d.2
      let e := mbqcSplitPlacement d.vertices data work hData hWork
      sweep (mbqcBankJobCode d data work) = tup ((grid.schedule.map (remapStep e)).map roundCode) ∧
        finish (mbqcBankJobCode d data work) = tup ((grid.downgradeSchedule.map (remapStep e)).map roundCode) := by
  obtain ⟨compact,hCompact,hc⟩ := affineMBQCSchedule_polytime
  obtain ⟨terminal,hTerminal,ht⟩ := affineMBQCDowngradeSchedule_polytime
  obtain ⟨wire,hWire,hw⟩ := mbqcSplitPlacement_word_polytime
  obtain ⟨remap,hRemap,hr⟩ := remapMBQCRounds_polytime
  obtain ⟨area,hArea,ha⟩ := mul (argument (1 : Fin 4)) (argument 0)
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let dimensions (w : Str) := tup [field 0 w,field 1 w]
  have hDimensions : PolyTimeComputable dimensions := (hField 0).tup2 (hField 1)
  let locations (w : Str) := tup [area w,field 2 w,field 3 w]
  have hLocations : PolyTimeComputable locations := by
    apply tuple_polytime [area,field 2,field 3]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hArea
    · exact hField 2
    · exact hField 3
  let positioned := wire ∘ locations
  have hPositioned : PolyTimeComputable positioned := hWire.comp hLocations
  refine ⟨fun w => remap (tup [positioned w,compact (dimensions w)]),fun w => remap (tup [positioned w,terminal (dimensions w)]),
    hRemap.comp (hPositioned.tup2 (hCompact.comp hDimensions)),hRemap.comp (hPositioned.tup2 (hTerminal.comp hDimensions)),?_⟩
  intro d data work n hData hWork
  let e : Fin (MBQCQuantumGrid.width d.1 d.2) ↪ Fin n := mbqcSplitPlacement d.vertices data work hData hWork
  let w := mbqcBankJobCode d data work
  let a : Fin 4 → ℕ := ![d.1,d.2,data,work]
  have he (i : Fin 4) : field i w = unary (a i) := hF i (fun j => unary (a j))
  have hDim : dimensions w = tup [unary d.1,unary d.2] := by
    dsimp only [dimensions]
    rw [he 0,he 1]
    rfl
  have hPos : positioned w = wireList (List.ofFn e) := by
    change wire (tup [area w,field 2 w,field 3 w]) = _
    rw [show area w = unary d.vertices from ha a,he 2,he 3]
    exact hw d.vertices data work n hData hWork
  constructor
  · change remap (tup [positioned w,compact (dimensions w)]) = _
    rw [hPos,hDim,hc]
    exact hr e (MBQCQuantumGrid.affine d.1 d.2).schedule
  · change remap (tup [positioned w,terminal (dimensions w)]) = _
    rw [hPos,hDim]
    have hOut := ht d.1 d.2
    change terminal (tup [unary d.1,unary d.2]) = _ at hOut
    rw [hOut]
    exact hr e (MBQCQuantumGrid.affine d.1 d.2).downgradeSchedule

private theorem tup_append (ls rs : List Str) : tup (ls ++ rs) = tup ls ++ tup rs := List.flatMap_append ..

/-- Compile both passes across consecutive physical copy banks. Input
framing is the ordered list of public copy-bank records. -/
theorem placedMBQCSteps_fromJobs_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n data work : ℕ) (copies : List MBQCDimensions)
      (hData : data+mbqcVertexCount copies ≤ work) (hWork : work+mbqcVertexCount copies*7 ≤ n),
      f (tup (mbqcBankJobs data work copies)) =
        let p := placedMBQCSteps data work copies hData hWork
        tup [tup (p.1.map roundCode),tup (p.2.map roundCode)] := by
  obtain ⟨edges,finish,hEdges,hFinish,h⟩ := mbqcOneBank_polytime
  obtain ⟨sweep,hSweep,hs⟩ := StackMachineComposition.TupleMap.map_polytime hEdges
  obtain ⟨terminal,hTerminal,ht⟩ := StackMachineComposition.TupleMap.map_polytime hFinish
  refine ⟨fun w => tup [sweep w,terminal w],hSweep.tup2 hTerminal,?_⟩
  intro n data work copies hData hWork
  have hAll (data work : ℕ) (copies : List MBQCDimensions)
      (hi : data+mbqcVertexCount copies ≤ work) (hj : work+mbqcVertexCount copies*7 ≤ n) :
      let p := placedMBQCSteps data work copies hi hj
      ((mbqcBankJobs data work copies).flatMap edges) = tup (p.1.map roundCode) ∧
      ((mbqcBankJobs data work copies).flatMap finish) = tup (p.2.map roundCode) := by
    induction copies generalizing data work with
    | nil => exact ⟨rfl,rfl⟩
    | cons d ds ih =>
      have hi₁ : data+d.vertices ≤ work := by rw [mbqcVertexCount_cons] at hi; omega
      have hj₁ : work+d.vertices*7 ≤ n := by rw [mbqcVertexCount_cons,Nat.add_mul] at hj; omega
      have hi₂ : data+d.vertices+mbqcVertexCount ds ≤ work+d.vertices*7 := by rw [mbqcVertexCount_cons] at hi; omega
      have hj₂ : work+d.vertices*7+mbqcVertexCount ds*7 ≤ n := by rw [mbqcVertexCount_cons,Nat.add_mul] at hj; omega
      have hHead := h d data work n hi₁ hj₁
      have hTail := ih (data+d.vertices) (work+d.vertices*7) hi₂ hj₂
      simp only [mbqcBankJobs,List.flatMap_cons,placedMBQCSteps,List.map_append,tup_append,hHead.1,hHead.2,hTail.1,hTail.2]
      constructor <;> first | rfl | trivial
  change tup [sweep (tup (mbqcBankJobs data work copies)),terminal (tup (mbqcBankJobs data work copies))] = _
  rw [hs,ht,(hAll data work copies hData hWork).1,(hAll data work copies hData hWork).2]

/-- Uniform honest MBQC sweep and downgrade passes from public geometry
and the two physical bank offsets. -/
theorem placedMBQCSteps_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n data work : ℕ) (ds : List MBQCDimensions)
      (hData : data+mbqcVertexCount ds ≤ work) (hWork : work+mbqcVertexCount ds*7 ≤ n),
      f (tup [unary data,unary work,tup (ds.map MBQCDimensions.code)]) =
        let p := placedMBQCSteps data work ds hData hWork
        tup [tup (p.1.map roundCode),tup (p.2.map roundCode)] := by
  obtain ⟨jobs,hJobs,hj⟩ := mbqcBankJobs_polytime
  obtain ⟨encode,hEncode,he⟩ := placedMBQCSteps_fromJobs_polytime
  refine ⟨encode ∘ jobs,hEncode.comp hJobs,?_⟩
  intro n data work ds hData hWork
  simp only [Function.comp_apply,hj,he n data work ds hData hWork]

end QSampVerif
