import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphPositiveCell
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphContiguousBank

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 11600
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ

/-- The two original Fourier tapes use the same raw graph record.
Changing just the master frame evaluates its actual diagonal at that
frame and retains the selected continuation, angles and correction. -/
theorem originalRankedGraphPhysicalDiagonal_masterFrame {A O S : Type*}
    [Fintype A] [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S]
    {P : Prover} {cap start : ℕ} {p q : List MBQCCopyPlan}
    (master : MBQCOriginalRankedGraphRecord P p S cap start)
    (geom : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (columns : ∀ i : Fin q.length, 0 < q[i].shape.columns)
    (side : MBQCOriginalRosterCoherentSide P.n q S 0) (selected : A ↪ Rows q) (aux : Matrix S S ℂ)
    (observe : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ))
    (f : master.LiteralPhysicalPath) (table : ℕ → Bool) :
    let r := (master.onPath f.1 f.2.1 f.2.2).transport geom
    let frame := MBQCOriginalCopyChoices.ofFunction table 0 r.count
    originalRankedGraphPhysicalDiagonal {master with frame := table} geom columns side selected aux observe f =
      (r.withFrameTape frame).selectedPositiveOutput columns side selected aux observe := by
  intro r frame
  rw [← r.selectedPairedOutput_diagonalFrame columns side frame selected aux observe]
  rfl

end

end QSampVerif.HNTest.NativeMeasurement
