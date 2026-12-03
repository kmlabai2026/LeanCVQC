import Theorems.Lem_QSampVerif_MBQCVerifierPlans
import Theorems.Lem_QSampVerif_VerifierPrefixView
import Theorems.Lem_QSampVerif_RSPTapeField

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

def mbqcRealMask (plans : List MBQCCopyPlan) : Str := plans.map (fun p => p.choice.isReal)

def mbqcRealPositions (plans : List MBQCCopyPlan) : List ℕ :=
  (List.range plans.length).filter (fun i => (mbqcRealMask plans).getD i false)

/-- Each run supplies its first requested number of real outputs in
increasing copy order, which fixes the assignment to distillation leaves. -/
def mbqcRunReveal (needed : ℕ) (plans : List MBQCCopyPlan) : Str :=
  tup [mbqcRealMask plans,tup (((mbqcRealPositions plans).take needed).map unary)]

private theorem mbqcRealMask_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ plans : List MBQCCopyPlan, f (tup (plans.map MBQCCopyPlan.encode)) = mbqcRealMask plans := by
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let color := field 0 ∘ field 0 ∘ field 0
  have hColor : PolyTimeComputable color := ((hField 0).comp (hField 0)).comp (hField 0)
  obtain ⟨real,hReal,hr⟩ := FiniteStateReadout.bounded_polytime 2 (fun w => [!(w.getD 0 false)])
  obtain ⟨f,hf,hs⟩ := StackMachineComposition.TupleMap.map_polytime (hReal.comp hColor)
  refine ⟨f,hf,?_⟩
  intro plans
  have hCell (p : MBQCCopyPlan) : real (color p.encode) = [p.choice.isReal] := by
    let shape := p.shape.encode
    let angle := tup (p.angles.map fun a => List.ofFn (MBQCPadWord.phaseBits a))
    let first := tup [HNTest.RSPCopyShape.colorBits p.shape.trapColor,unary p.shape.rows]
    change real (field 0 (field 0 (field 0 (tup [shape,angle])))) = _
    rw [show field 0 (tup [shape,angle]) = shape from hF 0 ![shape,angle],
      show field 0 shape = first from hF 0 ![first,unary p.shape.columns],
      show field 0 first = HNTest.RSPCopyShape.colorBits p.shape.trapColor from
        hF 0 ![HNTest.RSPCopyShape.colorBits p.shape.trapColor,unary p.shape.rows],hr _ (by cases p.shape.trapColor <;> rfl)]
    cases h : p.shape.trapColor <;> simp [MBQCCopyPlan.choice,h,HNTest.RSPCopyShape.colorBits,MBQCCopyChoice.isReal]
  rw [hs,List.flatMap_map]
  simp only [Function.comp_apply,hCell,mbqcRealMask]
  induction plans with
  | nil => rfl
  | cons p rest ih => simp only [List.flatMap_cons,List.singleton_append,List.map_cons,ih]

private theorem mbqcMarkedPositions_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ mask : Str, f (tup [mask,unary mask.length]) =
      tup (((List.range mask.length).filter (fun i => mask.getD i false)).map unary) := by
  obtain ⟨read,hRead,hr⟩ := RSPTapeField.read_polytime
  obtain ⟨pick,hPick,hp⟩ := unaryTupleLookup_polytime
  obtain ⟨bit,hBit,hb⟩ := FiniteStateReadout.bounded_polytime 1 (fun w => unary ((w.getD 0 false).toNat))
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let address := StringTransducers.rewriteBits [] (false :: encNat 1) (fun b => [b])
  have hAddress : PolyTimeComputable address := StringTransducers.rewriteBits_polytime ..
  let raw (w : Str) := read (address (field 1 w) ++ field 0 w)
  have hRaw : PolyTimeComputable raw := hRead.comp ((hAddress.comp (hField 1)).append (hField 0))
  let pair := StringTransducers.rewriteBits (selfDelim []) [] (fun b => [b]) ∘ selfDelim ∘ selfDelim ∘ field 1
  have hPair : PolyTimeComputable pair := (StringTransducers.rewriteBits_polytime ..).comp
    (StringTransducers.selfDelim_polytime.comp (StringTransducers.selfDelim_polytime.comp (hField 1)))
  let one (w : Str) := pick (tup [bit (raw w),pair w])
  have hOne : PolyTimeComputable one := hPick.comp ((hBit.comp hRaw).tup2 hPair)
  obtain ⟨f,hf,hs⟩ := NativeTemplateStream.indexedRows_polytime hOne
  refine ⟨f,hf,?_⟩
  intro mask
  have hRow (i : ℕ) : one (tup [mask,unary i]) = if mask.getD i false then selfDelim (unary i) else [] := by
    let w := tup [mask,unary i]
    have hi : field 1 w = unary i := hF 1 ![mask,unary i]
    have hw : field 0 w = mask := hF 0 ![mask,unary i]
    have ha : address (field 1 w) = encNat i ++ encNat 1 := by
      rw [hi]
      simp [address,StringTransducers.rewriteBits,encNat,unary,List.append_assoc]
    have hRawEq : raw w = [mask.getD i false] := by
      dsimp only [raw]
      rw [ha,hw,List.append_assoc,hr]
      rfl
    have hPairEq : pair w = tup [[],selfDelim (unary i)] := by
      simp [pair,hi,StringTransducers.rewriteBits,tup]
    change pick (tup [bit (raw w),pair w]) = _
    rw [hRawEq,hb _ (by simp),hPairEq]
    cases h : mask.getD i false
    · exact hp [[],selfDelim (unary i)] 0 (by change 0 < 2; decide)
    · exact hp [[],selfDelim (unary i)] 1 (by change 1 < 2; decide)
  rw [hs,List.flatMap_congr (fun i _ => hRow i)]
  simp only [tup,List.flatMap_map]
  induction List.range mask.length with
  | nil => rfl
  | cons i rest ih =>
    cases h : mask.getD i false <;>
      simp only [List.flatMap_cons,List.filter_cons,h,Bool.false_eq_true,if_false,if_true,List.nil_append,ih]

/-- Send the real-copy mask and the predesignated increasing list of
distillation inputs after the terminal downgrade sweep. -/
theorem mbqcRunReveal_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (needed : ℕ) (plans : List MBQCCopyPlan), needed ≤ (mbqcRealPositions plans).length →
      f (tup [unary needed,tup (plans.map MBQCCopyPlan.encode)]) = mbqcRunReveal needed plans := by
  obtain ⟨mask,hMask,hm⟩ := mbqcRealMask_polytime
  obtain ⟨positions,hPositions,hp⟩ := mbqcMarkedPositions_polytime
  obtain ⟨take,hTake,ht⟩ := tuplePrefix_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let flags := mask ∘ field 1
  have hFlags : PolyTimeComputable flags := hMask.comp (hField 1)
  let all (w : Str) := positions (tup [flags w,unary (flags w).length])
  have hAll : PolyTimeComputable all := hPositions.comp (hFlags.tup2 (unaryLength_polytime.comp hFlags))
  let selected (w : Str) := take (tup [all w,field 0 w])
  have hSelected : PolyTimeComputable selected := hTake.comp (hAll.tup2 (hField 0))
  refine ⟨fun w => tup [flags w,selected w],hFlags.tup2 hSelected,?_⟩
  intro needed plans hNeed
  let table := tup (plans.map MBQCCopyPlan.encode)
  let w := tup [unary needed,table]
  have hFlags' : flags w = mbqcRealMask plans := by
    change mask (field 1 w) = _
    rw [show field 1 w = table from hF 1 ![unary needed,table]]
    exact hm plans
  have hAll' : all w = tup ((mbqcRealPositions plans).map unary) := by
    dsimp only [all]
    rw [hFlags',hp]
    simp only [mbqcRealPositions,mbqcRealMask,List.length_map]
  have hSelected' : selected w = tup (((mbqcRealPositions plans).take needed).map unary) := by
    dsimp only [selected]
    rw [hAll',show field 0 w = unary needed from hF 0 ![unary needed,table],ht _ _ (by simpa only [List.length_map] using hNeed),
      List.map_take]
  change tup [flags w,selected w] = _
  rw [hFlags',hSelected']
  rfl

end QSampVerif
