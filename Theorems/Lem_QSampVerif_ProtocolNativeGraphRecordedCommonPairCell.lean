import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphPairCell

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 11400
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.OriginalRankedGraphPairCell

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

/-- On an admitted original roster, the common-record paired cell
is the literal Fourier row of the original observer. Its two frame
tables, both source arms and the complete raw path are explicit. -/
theorem output_ofLiteralPath {A O S : Type*}
    [Fintype A] [Fintype S] [DecidableEq S]
    {P : Prover} {p q : List MBQCCopyPlan} {cap start : ℕ}
    {master : MBQCOriginalRankedGraphRecord P p S cap start}
    (C : OriginalRankedGraphPairCell master A O q) (hActive : C.active = true)
    (leftFrame rightFrame : ℕ → Bool) (aux : Matrix S S ℂ) (raw : master.LiteralPhysicalPath) :
    let m := MBQCOriginalRankedGraphRecord.ofLiteralPath (P := P) (p := p) (S := S) (cap := cap)
      raw.1 raw.2.2 master.angles master.correction (fun _ => false) raw.2.1
    let r := m.transport C.geometry
    C.output leftFrame rightFrame aux raw =
      r.selectedPairedOutput C.columns C.left C.right
        (MBQCOriginalCopyChoices.ofFunction leftFrame 0 r.count)
        (MBQCOriginalCopyChoices.ofFunction rightFrame 0 r.count)
        C.selected aux (C.observe raw) := by
  intro m r
  simp only [output,guardedObserver,hActive,if_true]
  rfl

end QSampVerif.HNTest.NativeMeasurement.OriginalRankedGraphPairCell
