import Theorems.Lem_QSampVerif_MBQCRealTrajectory
import Theorems.Lem_QSampVerif_BrickworkFixedGateSlots
import Theorems.Lem_QSampVerif_RealCopyCompiledRun

set_option autoImplicit false

namespace QSampVerif.MBQCRealTrajectory

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

variable {rows : ℕ}

private def verticalActions (rows column : ℕ) : List (RealCopyBrickworkAction rows) :=
  (verticalMode column).toList.map RealCopyBrickworkAction.vertical

private def interleave : ℕ → List (Fin rows → ZMod 8) → List (RealCopyBrickworkAction rows)
  | _, [] => []
  | j, a :: as => RealCopyBrickworkAction.horizontal a ::
      (verticalActions rows (j+1) ++ interleave (j+1) as)

private theorem interleave_append (j : ℕ) (as bs : List (Fin rows → ZMod 8)) :
    interleave j (as ++ bs) = interleave j as ++ interleave (j+as.length) bs := by
  induction as generalizing j with
  | nil => simp [interleave]
  | cons a l ih =>
    simp [interleave,ih,List.append_assoc]
    congr 1
    omega

private theorem interleave_range (j : ℕ) (as : List (Fin rows → ZMod 8)) :
    interleave j as = (List.range as.length).flatMap (fun i =>
      RealCopyBrickworkAction.horizontal (as.getD i (fun _ => 0)) :: verticalActions rows (j+i+1)) := by
  induction as generalizing j with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,interleave,ih]
    simp only [List.getD_cons_zero,List.getD_cons_succ,List.cons_append]
    congr 2
    apply List.flatMap_congr
    intro i _
    congr 1
    congr 1
    omega

private def runActions (hr : 2 ≤ rows) (xs : List (RealCopyBrickworkAction rows)) (u : QState rows) : QState rows :=
  xs.foldl (fun v s => s.logical hr *ᵥ v) u

private theorem runActions_append (hr : 2 ≤ rows) (a b : List (RealCopyBrickworkAction rows)) (u : QState rows) :
    runActions hr (a ++ b) u = runActions hr b (runActions hr a u) :=
  List.foldl_append

private theorem runActions_matrix (hr : 2 ≤ rows) (xs : List (RealCopyBrickworkAction rows)) (u : QState rows) :
    runActions hr xs u = realCopyBrickworkLogicalProduct hr xs *ᵥ u := by
  induction xs generalizing u with
  | nil => simp [runActions,realCopyBrickworkLogicalProduct]
  | cons s xs ih =>
    simp only [runActions,List.foldl_cons]
    change runActions hr xs (s.logical hr *ᵥ u) = _
    rw [ih,Matrix.mulVec_mulVec]
    simp [realCopyBrickworkLogicalProduct,List.reverse_cons,List.prod_append, List.map_append]

private theorem runActions_vertical (hr : 2 ≤ rows) (j : ℕ) (u : QState rows) :
    runActions hr (verticalActions rows j) u = verticalMatrix hr j *ᵥ u := by
  cases h : verticalMode j <;>
    simp [verticalActions,verticalMatrix,h,runActions, RealCopyBrickworkAction.logical]

private theorem runActions_slice (hr : 2 ≤ rows) (angle : ℕ → ℕ → ZMod 8) (i : ℕ) (u : QState rows) :
    runActions hr (RealCopyBrickworkAction.horizontal (fun r => angle r.val i) :: verticalActions rows (i+1)) u =
      verticalMatrix hr (i+1) *ᵥ (realCopyLogicalHorizontal (fun r => angle r.val i) *ᵥ u) := by
  rw [← runActions_vertical hr (i+1)]
  rfl

private theorem prefixActions (hr : 2 ≤ rows) (cols : ℕ) (angle : ℕ → ℕ → ZMod 8) (u : QState rows)
    (k : ℕ) (hk : k < cols) :
    verticalMatrix hr k *ᵥ ((List.finRange cols).take k).foldl (fun v c => logicalColumn hr angle c v) u =
      runActions hr ((List.range k).flatMap (fun i =>
        RealCopyBrickworkAction.horizontal (fun r => angle r.val i) :: verticalActions rows (i+1))) u := by
  induction k with
  | zero =>
    simp only [List.take_zero,List.range_zero,List.flatMap_nil,List.foldl_nil]
    simp [runActions,verticalMatrix,verticalMode]
  | succ k ih =>
    have hlt : k < cols := Nat.lt_of_succ_lt hk
    have hTake : (List.finRange cols).take (k+1) = (List.finRange cols).take k ++ [⟨k,hlt⟩] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hlt),List.getElem_finRange]
      rfl
    rw [hTake, List.foldl_append,List.foldl_cons,List.foldl_nil,List.range_succ,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,runActions_append,runActions_slice,← ih hlt]
    simp only [logicalColumn, if_pos (show (⟨k,hlt⟩ : Fin cols).val+1 < cols from hk)]

private theorem outputAsActions (hr : 2 ≤ rows) (cols : ℕ) (hCols : 0 < cols)
    (angle : ℕ → ℕ → ZMod 8) (u : QState rows) :
    logicalOutput hr angle cols u = runActions hr ((List.range (cols-1)).flatMap (fun i =>
      RealCopyBrickworkAction.horizontal (fun r => angle r.val i) :: verticalActions rows (i+1))) u := by
  let k := cols-1
  have hk : k < cols := by unfold k; omega
  have hEnd : k+1 = cols := by unfold k; omega
  have hTake : List.finRange cols = (List.finRange cols).take k ++ [⟨k,hk⟩] := by
    have h := List.take_succ_eq_append_getElem (l := List.finRange cols) (i := k) (by simpa using hk)
    rw [hEnd,List.take_of_length_le (by simp),List.getElem_finRange] at h
    exact h
  unfold logicalOutput
  rw [hTake,List.foldl_append,List.foldl_cons,List.foldl_nil]
  have hLast : ¬ (⟨k,hk⟩ : Fin cols).val+1 < cols := by change ¬k+1<cols; omega
  simp only [logicalColumn,if_neg hLast]
  exact prefixActions hr cols angle u k hk

private theorem interleave_strips (hr : 2 ≤ rows) (strips : List (BrickworkStripPair rows)) (offset : ℕ) :
    interleave (8*offset) (brickworkAngleColumns hr strips) = realCopyBrickworkActions hr strips := by
  induction strips generalizing offset with
  | nil => rfl
  | cons s ss ih =>
    have hAngles : brickworkAngleColumns hr (s::ss) =
        ((realCopyStripActions hr false s.even ++ realCopyStripActions hr true s.odd).filterMap
          RealCopyBrickworkAction.angleColumn) ++ brickworkAngleColumns hr ss := by
      simp only [brickworkAngleColumns,realCopyBrickworkActions,List.filterMap_append]
      rfl
    let left := (realCopyStripActions hr false s.even ++ realCopyStripActions hr true s.odd).filterMap
      RealCopyBrickworkAction.angleColumn
    have hLength : left.length = 8 := rfl
    have hOffset : 8*offset+left.length = 8*(offset+1) := by rw [hLength]; omega
    rw [hAngles,interleave_append]
    change interleave (8*offset) left ++ interleave (8*offset+left.length) (brickworkAngleColumns hr ss) = _
    rw [hOffset,ih]
    change _ = (realCopyStripActions hr false s.even ++ realCopyStripActions hr true s.odd) ++ _
    congr 1
    have hV₁ : verticalMode (8*offset+1) = none := by
      have h : (8*offset+1)%8 = 1 := by omega
      simp [verticalMode,h]
    have hV₂ : verticalMode (8*offset+2) = some false := by
      have h : (8*offset+2)%8 = 2 := by omega
      simp [verticalMode,h]
    have hV₃ : verticalMode (8*offset+3) = none := by
      have h : (8*offset+3)%8 = 3 := by omega
      simp [verticalMode,h]
    have hV₄ : verticalMode (8*offset+4) = some false := by
      have h : (8*offset+4)%8 = 4 := by omega
      simp [verticalMode,h]
    have hV₅ : verticalMode (8*offset+5) = none := by
      have h : (8*offset+5)%8 = 5 := by omega
      simp [verticalMode,h]
    have hV₆ : verticalMode (8*offset+6) = some true := by
      have h : (8*offset+6)%8 = 6 := by omega
      simp [verticalMode,h]
    have hV₇ : verticalMode (8*offset+7) = none := by
      have h : (8*offset+7)%8 = 7 := by omega
      simp [verticalMode,h]
    have hV₈ : verticalMode (8*offset+8) = some true := by
      have h : (8*offset+8)%8 = 0 := by omega
      simp [verticalMode,h]
    simp only [left,List.filterMap_append,realCopyStripActions,List.filterMap_cons,
      RealCopyBrickworkAction.angleColumn,List.filterMap_nil]
    simp [interleave,verticalActions,
      Nat.add_assoc,hV₁,hV₂,hV₃,hV₄,hV₅,hV₆,hV₇,hV₈]

set_option maxHeartbeats 1000000 in
/-- The literal angle table for compiled strips implements the ordered
strip product on the original entangled register. -/
theorem strip_output (hr : 2 ≤ rows) (strips : List (BrickworkStripPair rows)) (u : QState rows) :
    let cols := 8*strips.length+1
    let angle := fun r c => (brickworkMBQCAngles hr strips).getD (c*rows+r) 0
    logicalOutput hr angle cols u = brickworkStripPairProduct hr strips *ᵥ u := by
  let cols := 8*strips.length+1
  let angle := fun r c => (brickworkMBQCAngles hr strips).getD (c*rows+r) 0
  let as := brickworkAngleColumns hr strips
  have hCols : 0 < cols := by unfold cols; omega
  have hLen : as.length = cols-1 := by simp [as,cols]
  have hActions : (List.range (cols-1)).flatMap (fun i =>
      RealCopyBrickworkAction.horizontal (fun r : Fin rows => angle r.val i) :: verticalActions rows (i+1)) =
      interleave 0 as := by
    rw [interleave_range, hLen]
    apply List.flatMap_congr
    intro i hi
    have hLt : i < as.length := by rw [hLen]; exact List.mem_range.mp hi
    simp only [Nat.zero_add]
    congr 1
    apply congrArg RealCopyBrickworkAction.horizontal
    funext r
    exact (brickworkMBQCAngles_at hr strips i hLt r).trans
      (congrFun (List.getD_eq_getElem _ _ hLt) r).symm
  change logicalOutput hr angle cols u = _
  rw [outputAsActions hr cols hCols angle u, hActions,
    show interleave 0 as = realCopyBrickworkActions hr strips from interleave_strips hr strips 0,
    runActions_matrix, realCopyBrickworkActions_logical]

/-- The actual column-major angle table for a compiled native circuit
implements that circuit up to one global phase. -/
theorem compiled_output {n : ℕ} (C : Layered n) (slots : ℕ) (u : QState (n+2)) :
    let hr : 2 ≤ n+2 := by omega
    let strips := brickworkFixedStrips C slots
    let cols := 8*strips.length+1
    let angle := fun r c => (brickworkMBQCAngles hr strips).getD (c*(n+2)+r) 0
    ∃ z : ℂ, ‖z‖ = 1 ∧ logicalOutput hr angle cols u = z • runLayered (brickworkPaddedCircuit C) u := by
  let hr : 2 ≤ n+2 := by omega
  let strips := brickworkFixedStrips C slots
  obtain ⟨z,hz,h⟩ := brickworkFixedStrips_apply C slots u
  exact ⟨z,hz,(strip_output hr strips u).trans h⟩

/-- The angle table for the private preparation slots implements the
exact native word, including all inactive fixed-size slots. -/
theorem fixedSlot_output {n : ℕ} (gates : List (Option (Instr n))) (u : QState (n+2)) :
    let p := fixedGateSlotCopyPlan gates none
    let hr : 2 ≤ n+2 := by omega
    let angle := fun r c => p.angles.getD (c*(n+2)+r) 0
    ∃ z : ℂ, ‖z‖ = 1 ∧ logicalOutput hr angle p.shape.columns u =
      z • runLayered (brickworkPaddedCircuit (gates.map Option.toList)) u := by
  let hr : 2 ≤ n+2 := by omega
  let strips := brickworkFixedGateSlots gates
  obtain ⟨z,hz,h⟩ := brickworkFixedGateSlots_run gates u
  have hRun := strip_output hr strips u
  rw [brickworkFixedGateSlots_length] at hRun
  exact ⟨z,hz,hRun.trans h⟩

private theorem dyad_unit_smul {X : Type*} (z : ℂ) (hz : ‖z‖ = 1) (v : X → ℂ) :
    Matrix.vecMulVec (z • v) (star (z • v)) = Matrix.vecMulVec v (star v) := by
  have hOne : z * star z = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]
  ext x y
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul]
  rw [show z * v x * (star (v y) * star z) = (z * star z) * (v x * star (v y)) by ring, hOne, one_mul]

/-- The actual private fixed-slot native copy leaves the terminal Pauli
dyad of the intended preparation circuit, in original row order. -/
theorem fixedSlot_nativeOutputMarginal {n width : ℕ} (gates : List (Option (Instr n)))
    (L : MBQCQuantumGrid (n+2) (fixedGateSlotCopyPlan gates none).shape.columns width)
    (B : MBQCCopyReplay) (hRows : B.rows = n+2)
    (hChoice : B.choice = .real (fun r c => (fixedGateSlotCopyPlan gates none).angles.getD (c*(n+2)+r) 0))
    (ket : Fin width → Bool → ℂ) (u : QState (n+2)) (hNorm : bornWeight u = 1)
    (hReady : Ready L B ⟨0,by simp [fixedGateSlotCopyPlan]⟩ ket) :
    let cols := (fixedGateSlotCopyPlan gates none).shape.columns
    let last : Fin cols := ⟨cols-1,by simp [cols,fixedGateSlotCopyPlan]⟩
    let start := MBQCRegister.state (MBQCNativeTerminal.address L ⟨0,by simp [fixedGateSlotCopyPlan]⟩)
      (realCopyRowPad (fun r => B.initial r.val 0) *ᵥ u) ket
    let keys (r : Fin (n+2)) := B.outputKey cols r.val
    let measured := (brickworkEdges (n+2) cols).foldl (TrapCopy.edgeResponse L B) start
    let done := (List.finRange (n+2)).foldl (MBQCNativeTerminal.response L last keys) measured
    let result := terminalPauli keys *ᵥ runLayered (brickworkPaddedCircuit (gates.map Option.toList)) u
    HNTest.NativeMeasurement.referenceMarginal (MBQCNativeTerminal.address L last)
        (Matrix.vecMulVec done (star done)) = (bornWeight done : ℂ) • Matrix.vecMulVec result (star result) := by
  let p := fixedGateSlotCopyPlan gates none
  let cols := p.shape.columns
  let angle := fun r c => p.angles.getD (c*(n+2)+r) 0
  let hr : 2 ≤ n+2 := by omega
  let hc : 0 < cols := by simp [cols,p,fixedGateSlotCopyPlan]
  let keys (r : Fin (n+2)) := B.outputKey cols r.val
  let logical := logicalOutput hr angle cols u
  let expected := runLayered (brickworkPaddedCircuit (gates.map Option.toList)) u
  obtain ⟨z,hz,hEq⟩ := fixedSlot_output gates u
  have hLogical : logical = z • expected := hEq
  have hNormOut : bornWeight logical = 1 := by
    rw [hLogical, bornWeight]
    simp only [Pi.smul_apply,smul_eq_mul,norm_mul,hz,one_mul]
    change bornWeight expected = 1
    exact (runLayered_preserves_born_weight _ _).trans hNorm
  have hNative := run_outputMarginal L hr B hRows angle hChoice hc ket u hReady hNormOut
  change _ = _ at hNative
  have hDyad : Matrix.vecMulVec (terminalPauli keys *ᵥ logical) (star (terminalPauli keys *ᵥ logical)) =
      Matrix.vecMulVec (terminalPauli keys *ᵥ expected) (star (terminalPauli keys *ᵥ expected)) := by
    rw [hLogical,Matrix.mulVec_smul,dyad_unit_smul z hz]
  exact hNative.trans (congrArg (fun D => _ • D) hDyad)

end

end QSampVerif.MBQCRealTrajectory
