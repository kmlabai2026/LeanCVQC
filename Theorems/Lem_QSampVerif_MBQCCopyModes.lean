import Theorems.Lem_QSampVerif_RSPMBQCCopyModes
import Theorems.Lem_QSampVerif_MBQCSplitBanks
import Theorems.Lem_QSampVerif_UnaryTupleLookup

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval HNTest MBQCPadWord

private theorem sourceMode_at (s : RSPCopyShape) {r c : ℕ} (hr : r < s.rows) (hc : c < s.columns) :
    s.modes[c*s.rows+r]? = some (RSPCopyShape.inputMode s.trapColor r c) := by
  let before : RSPCopyShape := {s with columns := c}
  let row := (List.range s.rows).map (fun j => RSPCopyShape.inputMode s.trapColor j c)
  let after := ((List.range (s.columns-(c+1))).map ((c+1)+·)).flatMap fun j =>
    (List.range s.rows).map (fun i => RSPCopyShape.inputMode s.trapColor i j)
  have hColumns : List.range s.columns = List.range c ++ c :: ((List.range (s.columns-(c+1))).map ((c+1)+·)) := by
    conv_lhs => rw [show s.columns = c+1+(s.columns-(c+1)) by omega]
    rw [List.range_add,List.range_succ (n := c),List.append_assoc]
    rfl
  have hSplit : s.modes = before.modes ++ (row ++ after) := by
    unfold RSPCopyShape.modes
    rw [hColumns]
    simp only [List.flatMap_append,List.flatMap_cons]
    rfl
  have hLen : before.modes.length = c*s.rows := by simp only [RSPCopyShape.modes_length,before,Nat.mul_comm]
  rw [hSplit,List.getElem?_append_right (by rw [hLen]; omega),hLen,Nat.add_sub_cancel_left]
  have hr' : r < row.length := by simpa only [row,List.length_map,List.length_range] using hr
  rw [List.getElem?_append_left hr']
  change (List.map (fun j => RSPCopyShape.inputMode s.trapColor j c) (List.range s.rows))[r]? = _
  rw [List.getElem?_map,List.getElem?_range hr]
  rfl

/-- A preparation graph has public dimensions and a private copy choice.
The real angle table is in the same column-major vertex order as the
retained source keys. Terminal angles are reserved fields. -/
structure MBQCCopyPlan where
  shape : RSPCopyShape
  angles : List (ZMod 8)

namespace MBQCCopyPlan

def choice (p : MBQCCopyPlan) : MBQCCopyChoice :=
  match p.shape.trapColor with
  | none => .real fun r c => p.angles.getD (c*p.shape.rows+r) 0
  | some color => .trap color

def modeTable (p : MBQCCopyPlan) : List Str :=
  match p.shape.trapColor with
  | none => p.angles.map fun a => List.ofFn (MBQCHorizontalMode.real a).bits
  | some _ => p.shape.modes.map fun m => List.ofFn (MBQCHorizontalMode.trap m.codeBit).bits

def encode (p : MBQCCopyPlan) : Str :=
  tup [p.shape.encode,tup (p.angles.map fun a => List.ofFn (phaseBits a))]

def Valid (p : MBQCCopyPlan) : Prop := p.shape.trapColor = none → p.angles.length = p.shape.rows*p.shape.columns

theorem modeTable_length (p : MBQCCopyPlan) (hp : p.Valid) :
    p.modeTable.length = p.shape.rows * p.shape.columns := by
  cases h : p.shape.trapColor with
  | none => simpa [modeTable,h] using hp h
  | some c => simp [modeTable,h]

theorem modeTable_at (p : MBQCCopyPlan) (hp : p.Valid) {r c : ℕ} (hr : r < p.shape.rows) (hc : c < p.shape.columns) :
    p.modeTable[c*p.shape.rows+r]? = some (List.ofFn (p.choice.mode r c).bits) := by
  cases h : p.shape.trapColor with
  | none =>
    have hArea := Nat.mul_le_mul_right p.shape.rows (Nat.succ_le_of_lt hc)
    rw [Nat.succ_mul] at hArea
    have hi : c*p.shape.rows+r < p.angles.length := by rw [hp h,Nat.mul_comm p.shape.rows p.shape.columns]; omega
    simp only [modeTable,choice,h,List.getElem?_map,MBQCCopyChoice.mode]
    rw [List.getElem?_eq_getElem hi,List.getD_eq_getElem _ _ hi]
    rfl
  | some color =>
    simp only [modeTable,choice,h,List.getElem?_map,MBQCCopyChoice.mode]
    rw [sourceMode_at _ hr hc]
    simp only [Option.map_some,RSPCopyShape.inputMode,h]
    generalize (decide ((r+c)%2 = 1) == color) = checked
    cases checked <;> rfl

/-- Generate the literal per-vertex mode words from the same private plan
that supplies the source graph modes. -/
theorem modeTable_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ p : MBQCCopyPlan, f p.encode = tup p.modeTable := by
  obtain ⟨modes,hModes,hm⟩ := RSPCopyShape.modes_polytime
  obtain ⟨lookup,hLookup,hAt⟩ := unaryTupleLookup_polytime
  choose outer hOuter hO using (fun j : Fin 2 => tupField_polytime j)
  let colorFlag (w : Str) := unary (w.getD 0 false).toNat
  obtain ⟨flag,hFlag,hf⟩ := FiniteStateReadout.bounded_polytime 2 colorFlag
  let info := outer 0
  let color := outer 0 ∘ outer 0 ∘ info
  have hColor : PolyTimeComputable color := (hOuter 0).comp ((hOuter 0).comp (hOuter 0))
  let trapTable := StringTransducers.rewriteBits [] [] (fun t => selfDelim (List.ofFn (MBQCHorizontalMode.trap t).bits))
  have hTrap : PolyTimeComputable trapTable := StringTransducers.rewriteBits_polytime ..
  let angle := selfDelim ∘ (fun (w : Str) => false :: w)
  have hAngle : PolyTimeComputable angle := StringTransducers.selfDelim_polytime.comp (StringTransducers.prepend_polytime [false])
  obtain ⟨angleTable,hAngleTable,ha⟩ := StackMachineComposition.TupleMap.map_polytime hAngle
  let real (w : Str) := angleTable (outer 1 w)
  let trap (w : Str) := trapTable (modes (info w))
  have hReal : PolyTimeComputable real := hAngleTable.comp (hOuter 1)
  have hTraps : PolyTimeComputable trap := hTrap.comp (hModes.comp (hOuter 0))
  refine ⟨fun w => lookup (tup [flag (color w),tup [real w,trap w]]),
    hLookup.comp ((hFlag.comp hColor).tup2 (hReal.tup2 hTraps)),?_⟩
  intro p
  let angles := tup (p.angles.map fun a => List.ofFn (phaseBits a))
  let w := p.encode
  have hInfo : info w = p.shape.encode := hO 0 ![p.shape.encode,angles]
  have hAngles : outer 1 w = angles := hO 1 ![p.shape.encode,angles]
  let shapeHeader := tup [RSPCopyShape.colorBits p.shape.trapColor,unary p.shape.rows]
  have hInner : outer 0 p.shape.encode = shapeHeader := hO 0 ![shapeHeader,unary p.shape.columns]
  have hColorEq : color w = RSPCopyShape.colorBits p.shape.trapColor := by
    change outer 0 (outer 0 (info w)) = _
    rw [hInfo,hInner]
    exact hO 0 ![RSPCopyShape.colorBits p.shape.trapColor,unary p.shape.rows]
  change lookup (tup [flag (color w),tup [real w,trap w]]) = _
  rw [hColorEq,hf _ (by cases p.shape.trapColor <;> rfl)]
  cases h : p.shape.trapColor with
  | none =>
    change lookup (tup [unary 0,tup [real w,trap w]]) = _
    rw [hAt _ 0 (by change 0 < 2; decide)]
    change angleTable (outer 1 w) = _
    rw [hAngles,ha]
    have hWord (a : ZMod 8) : angle (List.ofFn (phaseBits a)) = selfDelim (List.ofFn (MBQCHorizontalMode.real a).bits) := by
      simp only [angle,Function.comp_apply,MBQCHorizontalMode.bits,List.ofFn_succ]
      rfl
    simp only [List.flatMap_map,hWord,modeTable,h,tup]
  | some c =>
    change lookup (tup [unary 1,tup [real w,trap w]]) = _
    rw [hAt _ 1 (by change 1 < 2; decide)]
    change trapTable (modes (info w)) = _
    rw [hInfo,hm]
    simp only [trapTable,StringTransducers.rewriteBits,rspModeWord,modeTable,h,tup,List.flatMap_map,
      List.nil_append,List.append_nil]

end MBQCCopyPlan

def mbqcPlanModeTable (ps : List MBQCCopyPlan) : List Str := ps.flatMap MBQCCopyPlan.modeTable

def MBQCCopyPlan.vertexCount (p : MBQCCopyPlan) : ℕ := p.shape.columns * p.shape.rows

theorem mbqcPlanModeTable_length (ps : List MBQCCopyPlan) (valid : ∀ p ∈ ps, p.Valid) :
    (mbqcPlanModeTable ps).length = (ps.map MBQCCopyPlan.vertexCount).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := valid p (List.mem_cons_self ..)
    have ht := ih (fun p hi => valid p (List.mem_cons_of_mem _ hi))
    simp only [mbqcPlanModeTable,List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,p.modeTable_length hp]
    change p.shape.rows*p.shape.columns + (mbqcPlanModeTable ps).length = _
    rw [ht,MBQCCopyPlan.vertexCount,Nat.mul_comm p.shape.rows p.shape.columns]

/-- The ordered global table agrees with each copy's private instruction,
using the same preceding-vertex count as retained source placement. -/
theorem mbqcPlanModeTable_at (ps : List MBQCCopyPlan) (valid : ∀ p ∈ ps, p.Valid)
    (i : Fin ps.length) (row col : ℕ) (hr : row < ps[i].shape.rows) (hc : col < ps[i].shape.columns) :
    let p := ps[i]
    let before := ((ps.take i.val).map MBQCCopyPlan.vertexCount).sum
    (mbqcPlanModeTable ps)[before+col*p.shape.rows+row]? = some (List.ofFn (p.choice.mode row col).bits) := by
  induction ps with
  | nil => exact Fin.elim0 i
  | cons p ps ih =>
    revert hr hc
    refine Fin.cases ?_ (fun index => ?_) i
    · intro hr hc
      have hp := valid p (List.mem_cons_self ..)
      have hR : row < p.shape.rows := hr
      have hC : col < p.shape.columns := hc
      have hArea := Nat.mul_le_mul_right p.shape.rows (Nat.succ_le_of_lt hC)
      rw [Nat.succ_mul] at hArea
      have hLocal : col*p.shape.rows+row < p.modeTable.length := by
        rw [p.modeTable_length hp,Nat.mul_comm p.shape.rows p.shape.columns]
        omega
      change (p.modeTable ++ mbqcPlanModeTable ps)[0+col*p.shape.rows+row]? = _
      rw [Nat.zero_add,List.getElem?_append_left hLocal]
      exact p.modeTable_at hp hR hC
    · intro hr hc
      have hp := valid p (List.mem_cons_self ..)
      have validRest (q : MBQCCopyPlan) (hq : q ∈ ps) : q.Valid := valid q (List.mem_cons_of_mem _ hq)
      have hRest := ih validRest index hr hc
      let later := ps[index]
      let i₀ := ((ps.take index.val).map MBQCCopyPlan.vertexCount).sum + col*later.shape.rows+row
      have hLen : p.modeTable.length = p.vertexCount := by rw [p.modeTable_length hp,MBQCCopyPlan.vertexCount,Nat.mul_comm]
      change (p.modeTable ++ mbqcPlanModeTable ps)[(p.vertexCount+((ps.take index.val).map MBQCCopyPlan.vertexCount).sum)+
          col*later.shape.rows+row]? = _
      rw [show (p.vertexCount+((ps.take index.val).map MBQCCopyPlan.vertexCount).sum)+col*later.shape.rows+row =
        p.modeTable.length+i₀ by rw [hLen]; unfold i₀; omega]
      rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
      exact hRest

theorem mbqcPlanModeTable_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ ps : List MBQCCopyPlan, f (tup (ps.map MBQCCopyPlan.encode)) = tup (mbqcPlanModeTable ps) := by
  obtain ⟨table,hTable,ht⟩ := MBQCCopyPlan.modeTable_polytime
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime hTable
  refine ⟨f,hf,fun ps => ?_⟩
  rw [h,List.flatMap_map]
  simp only [ht,mbqcPlanModeTable,tup,List.flatMap_assoc]

end QSampVerif
