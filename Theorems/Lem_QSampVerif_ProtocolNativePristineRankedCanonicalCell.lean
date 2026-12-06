import Theorems.Lem_QSampVerif_ProtocolNativePristineCanonicalRawCoordinates
import Theorems.Lem_QSampVerif_ProtocolNativePristineRankedProfileRead

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 15200
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical

attribute [local irreducible] protocolPreparationPublicSetup protocolPreparationGeometry protocolCoinPrecision protocolScale
  protocolPreparationFrontSetup protocolRosterPlansFromTape commonInput TargetCircuit.encode

private abbrev Roster (lam : ℕ) (C : TargetCircuit) :=
  PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C)
private abbrev K (lam : ℕ) (C : TargetCircuit) :=
  (protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side
private abbrev M (lam : ℕ) (C : TargetCircuit) := mbqcVertexCount (protocolPreparationGeometry lam C)
private abbrev cutoff (lam : ℕ) (C : TargetCircuit) := 256*(8*protocolScale lam C.encode.length)

/-- Move one shared raw cell to the actual original roster without
altering any of its raw data. The exact reader becomes the canonical
physical mode-book reader for that roster and the minority cutoff
is preserved. -/
def ProtocolNativePristineRankedRosterRawReaderOriginalCell {S : QFHEScheme}
    (front prior V : ClassicalVerifier) (source : PublicSource) (b lam : ℕ) (C : TargetCircuit)
    (P : Prover) (suffixCap boundary : ℕ) (referenceTape : Str)
    (p : RSPPublicSetup) [NeZero p.side] (hK : K lam C = p.side*p.side) (hSize : M lam C ≤ p.side*p.side)
    (_hp : p = protocolPreparationFrontSetup source b lam C suffixCap
      (protocolRosterPlansFromTape lam C boundary referenceTape))
    (reference : Question 9) (width : ℕ) (T : Finset (Fin (K lam C))) (f : ↥T → SourceDefectFamily)
    (majority : Bool) (q : Fin (cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (neg : Bool) (roster : Roster lam C) :
    Prop :=
    let N := rspAttemptCount p.calibration (K lam C) p.defect
    let tape := protocolNativePristineRankedRosterTape lam C boundary roster
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let actual := protocolPreparationFrontSetup source b lam C suffixCap plans
    let book : RSPPublicSetup := {p with modes := actual.modes}
    let valid := protocolPreparationFrontSetup_valid source b lam C suffixCap plans
    let hGeo := protocolRosterPlansFromTape_geometry lam C boundary tape
    let hSide := (protocolPreparationPublicSetup_sameSizes source b lam C suffixCap plans hGeo).1
    let hModes : book.modes.length = K lam C := valid.2.2.2.2.trans (congrArg (fun n : ℕ => n*n) hSide).symm
    let hGrid := hModes.trans hK
    let hPlace : mbqcPlanVertices plans ≤ book.side*book.side := (congrArg mbqcVertexCount hGeo).le.trans hSize
    let N' := rspAttemptCount book.calibration book.modes.length book.defect
    let hN : N = N' := congrArg (fun n => rspAttemptCount p.calibration n p.defect) hModes.symm
    let hm : M lam C = mbqcPlanVertices plans := (congrArg mbqcVertexCount hGeo).symm
    let marked := nativeSourceCastFamily hModes.symm T f
    let _ : NeZero book.side := inferInstanceAs (NeZero p.side)
    let after := List.ofFn (encodePreparationCoins (protocolPreparationCoinSlots lam C)
      (protocolCoinPrecision (protocolScale lam C.encode.length)) roster.1 roster.2)
    let read (n m : ℕ) (o : Qubits width) :=
      protocolNativePristineRankedPhysicalRawReader (S := S) front prior V lam C P book n m (K lam C) hModes.symm
        hGrid plans hPlace after width T f majority q word neg o
    let native (o : Qubits width) :=
      nativeSourcePristineGraphModeCellReader (S := S) P book N' book.modes.length (mbqcPlanVertices plans) hGrid
        hPlace book.modes rfl (fun _ => default) reference (fun _ => 0) marked.1 marked.2 (read N' (mbqcPlanVertices plans) o)
    let rankRead := protocolNativePristineRankedRosterRawReader (S := S) front prior V source b lam C P suffixCap boundary p hK hSize
      reference width T f majority q word neg roster
    let move := nativeSourcePristineGraphRawCell_originalBook (S := S) P p hN hm hK hSize book.modes hModes
      (fun _ _ => default) reference T f
    (book = actual ∧ tape.drop boundary = after) ∧
    ∀ cell : NativeSourcePristineGraphRawCell (S := S) P p N (K lam C) (M lam C) hK hSize (fun _ => default) reference T f,
      (move cell).minority = cell.minority ∧ ∀ o, cell.eval rankRead o = (move cell).eval (native o)

/-- Exact evaluation of the shared source cell on the original roster. -/
theorem protocolNativePristineRankedRosterRawReader_originalCell {S : QFHEScheme}
    (front prior V : ClassicalVerifier) (source : PublicSource) (b lam : ℕ) (C : TargetCircuit)
    (P : Prover) (suffixCap boundary : ℕ) (referenceTape : Str)
    (p : RSPPublicSetup) [NeZero p.side] (hK : K lam C = p.side*p.side) (hSize : M lam C ≤ p.side*p.side)
    (hp : p = protocolPreparationFrontSetup source b lam C suffixCap
      (protocolRosterPlansFromTape lam C boundary referenceTape))
    (reference : Question 9) (width : ℕ) (T : Finset (Fin (K lam C))) (f : ↥T → SourceDefectFamily)
    (majority : Bool) (q : Fin (cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (neg : Bool) (roster : Roster lam C) :
    ProtocolNativePristineRankedRosterRawReaderOriginalCell (S := S) front prior V source b lam C P suffixCap boundary
      referenceTape p hK hSize hp reference width T f majority q word neg roster := by
  unfold ProtocolNativePristineRankedRosterRawReaderOriginalCell
  intro N tape plans actual book valid hGeo hSide hModes hGrid hPlace N' hN hm marked inst after read native rankRead move
  have hBook : book = actual :=
    (congrArg (fun v : RSPPublicSetup => {v with modes := actual.modes}) hp).trans
      (protocolNativePristineGraphSetup_modes b lam C source suffixCap boundary referenceTape tape).1
  have hDrop : tape.drop boundary = after := by
    unfold tape after protocolNativePristineRankedRosterTape
    exact List.drop_left' List.length_replicate
  refine ⟨⟨hBook,hDrop⟩,?_⟩
  intro cell
  have hEval := nativeSourcePristineGraphRawCell_originalBook_eval (S := S) (Y := ℂ) P p hN hm hK hSize
    book.modes hModes (fun _ _ => default) reference T f cell
  refine ⟨hEval.1,?_⟩
  intro o
  have hMode := nativeSourcePristineGraphModeCellReader_originalBook (S := S) (Y := ℂ) P p hN hm hK hSize
    book.modes hModes (fun _ _ => default) reference (fun _ _ => 0) T f (fun n m => read n m o)
  have hSame := hEval.2 (native o)
  have hSameAt := (congrArg (fun reader => cell.eval reader) hMode).trans hSame
  exact (NativeSourcePristineGraphRawCell.eval_apply cell rankRead o).trans hSameAt

end QSampVerif.HNTest.NativeMeasurement
