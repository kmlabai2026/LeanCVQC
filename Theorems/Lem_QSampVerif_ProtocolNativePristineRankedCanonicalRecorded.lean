import Theorems.Lem_QSampVerif_ProtocolNativePristineRankedCanonicalCell
import Theorems.Lem_QSampVerif_ProtocolNativeGraphCanonicalProfileMarks

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 14600
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix

attribute [local irreducible] protocolPreparationPublicSetup protocolPreparationGeometry protocolCoinPrecision protocolScale
  protocolPreparationFrontSetup protocolRosterPlansFromTape commonInput TargetCircuit.encode

private abbrev Roster (lam : ℕ) (C : TargetCircuit) :=
  PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C)
private abbrev K (lam : ℕ) (C : TargetCircuit) :=
  (protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side
private abbrev M (lam : ℕ) (C : TargetCircuit) := mbqcVertexCount (protocolPreparationGeometry lam C)
private abbrev cutoff (lam : ℕ) (C : TargetCircuit) := 256*(8*protocolScale lam C.encode.length)

/-- Apply the authenticated original callback to one shared raw cell
at its exact roster. The failed score gives zero for the shared
reader. The admitted callback applies to that very same reader. The returned
proof has the exact record-specific proposition carried with it. -/
noncomputable def protocolNativePristineRankedRosterRawReader_recorded
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset geometry physicalBase : Str → Str}
    {pubFamily : ℕ → TargetCircuit → PublicSource}
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (referenceTape : Str)
    (p : RSPPublicSetup) [NeZero p.side] (hK : K lam C = p.side*p.side) (hSize : M lam C ≤ p.side*p.side)
    (hp : p = protocolPreparationFrontSetup (pubFamily lam C) b lam C (suffix (commonInput lam C)).length
      (protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length referenceTape))
    (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (neg : Bool) (roster : Roster lam C) (Result : Prop) {retainWitness : Bool}
    (hRecorded : ProtocolNativePristineCanonicalRawCellRecorded (S := S) (b := b) (front := front) (prior := prior) (V := V)
      (suffix := suffix) (pubFamily := pubFamily) hLayout P lam C (fun s => nativeOutputWord width (some s))
      (protocolNativePristineRankedRosterTape lam C (offset (commonInput lam C)).length roster) reference q Result true retainWitness)
    (advice : RSPPreparedSourceAdvice S p.security p.depth (V.msgBound (commonInput lam C)))
    (hCode : p.evalCode = sourceCircuit.code) {packetSize data gates reports : ℕ}
    (hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports)
    (hReport : reports ≤ V.msgBound (commonInput lam C)) (hNine : 9 ≤ V.msgBound (commonInput lam C))
    (cell : NativeSourcePristineGraphRawCell (S := S) P p (rspAttemptCount p.calibration (K lam C) p.defect)
      (K lam C) (M lam C) hK hSize (fun _ => default) reference T f)
    (hSmall : cell.minority ≤ cutoff lam C) : {claim : Prop // claim} :=
  let x := commonInput lam C
  let boundary := (offset x).length
  let suffixCap := (suffix x).length
  let N := rspAttemptCount p.calibration (K lam C) p.defect
  let tape := protocolNativePristineRankedRosterTape lam C boundary roster
  let plans := protocolRosterPlansFromTape lam C boundary tape
  let actual := protocolPreparationFrontSetup (pubFamily lam C) b lam C suffixCap plans
  let book : RSPPublicSetup := {p with modes := actual.modes}
  let valid := protocolPreparationFrontSetup_valid (pubFamily lam C) b lam C suffixCap plans
  let hGeo := protocolRosterPlansFromTape_geometry lam C boundary tape
  let hSide := (protocolPreparationPublicSetup_sameSizes (pubFamily lam C) b lam C suffixCap plans hGeo).1
  let hModes : book.modes.length = K lam C := valid.2.2.2.2.trans (congrArg (fun n : ℕ => n*n) hSide).symm
  let hGrid := hModes.trans hK
  let hPlace : mbqcPlanVertices plans ≤ book.side*book.side := (congrArg mbqcVertexCount hGeo).le.trans hSize
  let N' := rspAttemptCount book.calibration book.modes.length book.defect
  let hN : N = N' := congrArg (fun n => rspAttemptCount p.calibration n p.defect) hModes.symm
  let hm : M lam C = mbqcPlanVertices plans := (congrArg mbqcVertexCount hGeo).symm
  let _ : NeZero book.side := inferInstanceAs (NeZero p.side)
  let marked := nativeSourceCastFamily hModes.symm T f
  let actualWord := nativeSourceCastFamilyReply hModes.symm T f word
  let after := List.ofFn (encodePreparationCoins (protocolPreparationCoinSlots lam C)
    (protocolCoinPrecision (protocolScale lam C.encode.length)) roster.1 roster.2)
  let rankRead := protocolNativePristineRankedRosterRawReader (S := S) front prior V (pubFamily lam C) b lam C P
    suffixCap boundary p hK hSize reference width T f majority q word neg roster
  let hRank := protocolNativePristineRankedRosterRawReader_originalCell (S := S) front prior V (pubFamily lam C) b lam C P
    suffixCap boundary referenceTape p hK hSize hp reference width T f majority q word neg roster
  let moved := nativeSourcePristineGraphRawCell_originalBook (S := S) P p hN hm hK hSize book.modes hModes
    (fun _ _ => default) reference T f cell
  let m := mbqcPlanVertices plans
  let cipher : Fin N' → RSPAttemptCipherCoins S book.security book.depth := fun _ => default
  let read (later : Str) (o : Qubits width) := protocolNativePristineRankedPhysicalRawReader (S := S) front prior V lam C P book N' m
    (K lam C) hModes.symm hGrid plans hPlace later width T f majority q word neg o
  let rawRecord := hRecorded book hRank.1.1
  let advisedRecord := @rawRecord advice hCode packetSize data gates reports hPackets hReport hNine
  let bg := moved.1
  let full := moved.2.1
  let fields := moved.2.2
  let outside := fields.1
  let raw := fields.2.1
  let outTags := fields.2.2.1
  let unchecked := fields.2.2.2.1
  let tail := fields.2.2.2.2.1
  let copied := fields.2.2.2.2.2.1
  let tags := fields.2.2.2.2.2.2
  let pick := nativeSourcePristineGraphPick book N' book.modes.length cipher bg
  let windows := rspSourceKeepWindows pick (book.side*book.side) N'
  let marks := marked.1.map ((rspTagVertexOrder book.side).trans (finCongr hGrid.symm)).symm.toEmbedding
  let family (i : Fin windows.before.length) :=
    if h : Fin.cast (full.trans hGrid.symm) i ∈ marked.1 then
      some (marked.2 ⟨Fin.cast (full.trans hGrid.symm) i,h⟩) else none
  let hMarked := (nativeSourceLowCanonicalGraphFamily (d := marked.1.card+1) pick hGrid full marked.1
    (Nat.lt_succ_self _) marked.2).2.1
  let hRawMarked := nativeSourceCanonicalRawCell_family_marked marked.1 marked.2 (full.trans hGrid.symm)
  let orientation := nativeSourceCopiedOrientation marks copied
  let small : tagMinority marks orientation ≤ cutoff lam C := (hRank.2 cell).1.trans_le hSmall
  let recorded := advisedRecord hPlace bg cipher full marks marked.1 majority actualWord neg copied tags
    family hMarked hRawMarked outside raw outTags unchecked tail small
  let observation := recorded (cell.eval rankRead) (by
    intro o
    have hRankEq := (hRank.2 cell).2 o
    let eval (later : Str) := nativeSourcePristineGraphModeCellReader (S := S) P book N' book.modes.length m
      hGrid hPlace book.modes rfl cipher reference (fun _ => 0) marked.1 marked.2 (read later o)
      bg full outside raw outTags unchecked tail copied tags
    have hAfter : after = tape.drop boundary := hRank.1.2.symm
    have hSuffix := congrArg eval hAfter
    have hCanonical := nativeSourcePristineGraphModeCellReader_canonicalCell (S := S) P book N' m hGrid hPlace reference cipher
      marked.1 marked.2 (read (tape.drop boundary) o) bg full outside raw outTags unchecked tail copied tags
    exact hRankEq.trans (hSuffix.trans hCanonical))
  ⟨_, observation⟩

end QSampVerif.HNTest.NativeMeasurement
