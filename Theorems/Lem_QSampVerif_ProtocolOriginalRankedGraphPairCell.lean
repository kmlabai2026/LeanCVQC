import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphMasterFrames

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 13500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ

/-- The two original source arms share the same physical selected
observer, angles, terminal correction and marked profile indicator. -/
structure OriginalRankedGraphPairCell {P : Prover} {p : List MBQCCopyPlan} {S : Type*} [Fintype S] [DecidableEq S]
    {cap start : ℕ} (master : MBQCOriginalRankedGraphRecord P p S cap start) (A O : Type*) (q : List MBQCCopyPlan) where
  geometry : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions
  left : MBQCOriginalRosterCoherentSide P.n q S 0
  right : MBQCOriginalRosterCoherentSide P.n q S 0
  selected : A ↪ Rows q
  columns : ∀ i : Fin q.length, 0 < q[i].shape.columns
  active : Bool
  observe : master.LiteralPhysicalPath → (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ)

namespace OriginalRankedGraphPairCell

variable {P : Prover} {p q : List MBQCCopyPlan} {S A O : Type*} [Fintype S] [DecidableEq S]
    {cap start : ℕ} {master : MBQCOriginalRankedGraphRecord P p S cap start}

/-- One positive diagonal of the same original graph read. -/
def arm (C : OriginalRankedGraphPairCell master A O q) (right : Bool) (frame : ℕ → Bool) :
    OriginalRankedGraphPositiveCell {master with frame := frame} A O q :=
  ⟨C.geometry,if right then C.right else C.left,C.selected,C.columns,C.active,C.observe⟩

/-- Gate the original observer by the marked profile inside the full
rank law, with no conditioning of the raw edge or terminal paths. -/
def guardedObserver (C : OriginalRankedGraphPairCell master A O q) (f : master.LiteralPhysicalPath) :
    (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ) :=
  if C.active then C.observe f else 0

theorem arm_output [Fintype A] [Fintype O] [DecidableEq O] (C : OriginalRankedGraphPairCell master A O q)
    (right : Bool) (table : ℕ → Bool) (aux : Matrix S S ℂ) (f : master.LiteralPhysicalPath) :
    let r := (master.onPath f.1 f.2.1 f.2.2).transport C.geometry
    let frame := MBQCOriginalCopyChoices.ofFunction table 0 r.count
    (C.arm right table).output aux f = (r.withFrameTape frame).selectedPositiveOutput C.columns
      (if right then C.right else C.left) C.selected aux (C.guardedObserver f) := by
  intro r frame
  by_cases h : C.active = true
  · simpa only [arm,OriginalRankedGraphPositiveCell.output,guardedObserver,h,if_true] using
      originalRankedGraphPhysicalDiagonal_masterFrame master C.geometry C.columns
        (if right then C.right else C.left) C.selected aux (C.observe f) f table
  · simp only [arm,OriginalRankedGraphPositiveCell.output,guardedObserver,if_neg h,
      MBQCOriginalRankedGraphRecord.selectedPositiveOutput,Pi.zero_apply,LinearMap.zero_apply,Finset.sum_const_zero,smul_zero]
    simp only [Bool.eq_false_iff.mpr h,Bool.false_eq_true,if_false]

/-- Read both actual Fourier arms on the same literal raw graph path. -/
def output [Fintype A] (C : OriginalRankedGraphPairCell master A O q) (leftFrame rightFrame : ℕ → Bool)
    (aux : Matrix S S ℂ) (f : master.LiteralPhysicalPath) : O → ℂ :=
  let r : MBQCOriginalRankedGraphRecord P q S cap start := (master.onPath f.1 f.2.1 f.2.2).transport C.geometry
  let l := MBQCOriginalCopyChoices.ofFunction leftFrame 0 r.count
  let b := MBQCOriginalCopyChoices.ofFunction rightFrame 0 r.count
  r.selectedPairedOutput C.columns C.left C.right l b C.selected aux (C.guardedObserver f)

/-- An inactive source profile has zero output on each literal
physical graph path, before averaging the original ranked roster. -/
theorem output_inactive [Fintype A] (C : OriginalRankedGraphPairCell master A O q) (leftFrame rightFrame : ℕ → Bool)
    (aux : Matrix S S ℂ) (f : master.LiteralPhysicalPath) (inactive : C.active = false) :
    C.output leftFrame rightFrame aux f = 0 := by
  simp only [output,guardedObserver,inactive,Bool.false_eq_true,if_false,
    MBQCOriginalRankedGraphRecord.selectedPairedOutput,Pi.zero_apply,LinearMap.zero_apply,
    Finset.sum_const_zero,smul_zero]

end OriginalRankedGraphPairCell


end

end QSampVerif.HNTest.NativeMeasurement
