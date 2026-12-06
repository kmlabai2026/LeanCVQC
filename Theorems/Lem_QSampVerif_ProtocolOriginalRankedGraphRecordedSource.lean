import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphCommonSourcePath
import Theorems.Lem_QSampVerif_ProtocolNativePristineRankedCanonicalRecorded

set_option autoImplicit false
set_option maxHeartbeats 2700000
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

/-- A rejected packed source sector vanishes in the actual roster's
authenticated reader. The test uses the original source score and the
common marked replies, orientation and minority sign. -/
theorem protocolNativePristineRankedRosterRawReader_rejected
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
    (q : Fin (cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (neg : Bool) (roster : Roster lam C) (Result : Prop)
    {retainWitness : Bool}
    (hRecorded : ProtocolNativePristineCanonicalRawCellRecorded (S := S) (b := b) (front := front) (prior := prior) (V := V)
      (suffix := suffix) (pubFamily := pubFamily) hLayout P lam C (fun s => nativeOutputWord width (some s))
      (protocolNativePristineRankedRosterTape lam C (offset (commonInput lam C)).length roster) reference q Result true retainWitness)
    (advice : RSPPreparedSourceAdvice S p.security p.depth (V.msgBound (commonInput lam C)))
    (hCode : p.evalCode = sourceCircuit.code) {packetSize data gates reports : ℕ}
    (hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports)
    (hReport : reports ≤ V.msgBound (commonInput lam C)) (hNine : 9 ≤ V.msgBound (commonInput lam C))
    (cell : NativeSourcePristineGraphRawCell (S := S) P p (rspAttemptCount p.calibration (K lam C) p.defect)
      (K lam C) (M lam C) hK hSize (fun _ => default) reference T f)
    (hSmall : cell.minority ≤ cutoff lam C) :
  let x := commonInput lam C
  let boundary := (offset x).length
  let suffixCap := (suffix x).length
  let tape := protocolNativePristineRankedRosterTape lam C boundary roster
  let plans := protocolRosterPlansFromTape lam C boundary tape
  let actual := protocolPreparationFrontSetup (pubFamily lam C) b lam C suffixCap plans
  let book : RSPPublicSetup := {p with modes := actual.modes}
  let rankRead := protocolNativePristineRankedRosterRawReader (S := S) front prior V (pubFamily lam C) b lam C P
    suffixCap boundary p hK hSize reference width T f majority q word neg roster
  ¬ cell.originalSectorPass book.modes majority word neg q →
    ∀ o : Qubits width, (cell.eval rankRead) o = 0 := by
  intro x boundary suffixCap tape plans actual book rankRead hReject
  let valid := protocolPreparationFrontSetup_valid (pubFamily lam C) b lam C suffixCap plans
  let hGeo := protocolRosterPlansFromTape_geometry lam C boundary tape
  let hSide := (protocolPreparationPublicSetup_sameSizes (pubFamily lam C) b lam C suffixCap plans hGeo).1
  let hModes : book.modes.length = K lam C := valid.2.2.2.2.trans (congrArg (fun n : ℕ => n*n) hSide).symm
  let hN : rspAttemptCount p.calibration (K lam C) p.defect =
      rspAttemptCount book.calibration book.modes.length book.defect :=
    congrArg (fun n => rspAttemptCount p.calibration n p.defect) hModes.symm
  let hm : M lam C = mbqcPlanVertices plans := (congrArg mbqcVertexCount hGeo).symm
  let observed := protocolNativePristineRankedRosterRawReader_recorded (V := V) hLayout P lam C referenceTape
    p hK hSize hp reference width T f majority q word neg roster Result hRecorded advice hCode hPackets hReport hNine cell hSmall
  have hObservation := observed.2
  let moved := nativeSourcePristineGraphRawCell_originalBook (S := S) P p hN hm hK hSize book.modes hModes
    (fun _ _ => default) reference T f cell
  have hTransfer := nativeSourcePristineGraphRawCell_originalBook_sector (S := S) P p hN hm hK hSize book.modes hModes
    (fun _ _ => default) reference T f cell majority word neg q
  have hMoved : ¬ moved.originalSectorPass book.modes majority (nativeSourceCastFamilyReply hModes.symm T f word) neg q :=
    fun h => hReject (hTransfer.mp h)
  have hZero := hObservation.1
  apply hZero
  intro h
  apply hMoved
  constructor
  · exact h.1
  · exact h.2

/-- Obtain the admitted original roster's actual source log, Bell
observer, axis books and readout equality on the common packed cell. -/
noncomputable def protocolNativePristineRankedRosterRawReader_admitted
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
    (q : Fin (cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (neg : Bool) (roster : Roster lam C) (Result : Prop)
    (hRecorded : ProtocolNativePristineCanonicalRawCellRecorded (S := S) (b := b) (front := front) (prior := prior) (V := V)
      (suffix := suffix) (pubFamily := pubFamily) hLayout P lam C (fun s => nativeOutputWord width (some s))
      (protocolNativePristineRankedRosterTape lam C (offset (commonInput lam C)).length roster) reference q Result true true)
    (advice : RSPPreparedSourceAdvice S p.security p.depth (V.msgBound (commonInput lam C)))
    (hCode : p.evalCode = sourceCircuit.code) {packetSize data gates reports : ℕ}
    (hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports)
    (hReport : reports ≤ V.msgBound (commonInput lam C)) (hNine : 9 ≤ V.msgBound (commonInput lam C))
    (cell : NativeSourcePristineGraphRawCell (S := S) P p (rspAttemptCount p.calibration (K lam C) p.defect)
      (K lam C) (M lam C) hK hSize (fun _ => default) reference T f)
    (hSmall : cell.minority ≤ cutoff lam C) :
  let x := commonInput lam C
  let boundary := (offset x).length
  let suffixCap := (suffix x).length
  let tape := protocolNativePristineRankedRosterTape lam C boundary roster
  let plans := protocolRosterPlansFromTape lam C boundary tape
  let actual := protocolPreparationFrontSetup (pubFamily lam C) b lam C suffixCap plans
  let book : RSPPublicSetup := {p with modes := actual.modes}
  cell.originalSectorPass book.modes majority word neg q → {claim : Prop // claim} := by
  intro x boundary suffixCap tape plans actual book hPass
  let valid := protocolPreparationFrontSetup_valid (pubFamily lam C) b lam C suffixCap plans
  let hGeo := protocolRosterPlansFromTape_geometry lam C boundary tape
  let hSide := (protocolPreparationPublicSetup_sameSizes (pubFamily lam C) b lam C suffixCap plans hGeo).1
  let hModes : book.modes.length = K lam C := valid.2.2.2.2.trans (congrArg (fun n : ℕ => n*n) hSide).symm
  let hN : rspAttemptCount p.calibration (K lam C) p.defect =
      rspAttemptCount book.calibration book.modes.length book.defect :=
    congrArg (fun n => rspAttemptCount p.calibration n p.defect) hModes.symm
  let hm : M lam C = mbqcPlanVertices plans := (congrArg mbqcVertexCount hGeo).symm
  let observed := protocolNativePristineRankedRosterRawReader_recorded (V := V) hLayout P lam C referenceTape
    p hK hSize hp reference width T f majority q word neg roster Result hRecorded advice hCode hPackets hReport hNine cell hSmall
  have hObservation := observed.2
  let moved := nativeSourcePristineGraphRawCell_originalBook (S := S) P p hN hm hK hSize book.modes hModes
    (fun _ _ => default) reference T f cell
  have hTransfer := nativeSourcePristineGraphRawCell_originalBook_sector (S := S) P p hN hm hK hSize book.modes hModes
    (fun _ _ => default) reference T f cell majority word neg q
  have hMoved := hTransfer.mpr hPass
  have admitted := hObservation.2 (by
    constructor
    · exact hMoved.1
    · exact hMoved.2)
  exact ⟨_,admitted⟩

/-- If the literal common packed sector rejects, its readout vanishes
over the whole original exact ranked law. -/
theorem protocolNativePristineRankedProfileRawReader_rejected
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
    (q : Fin (cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (neg : Bool) (profile : Fin T.card → Bool) (Result : Prop)
    {retainWitness : Bool}
    (hRecorded : ∀ (roster : Roster lam C), ProtocolNativePristineCanonicalRawCellRecorded (S := S) (b := b) (front := front) (prior := prior) (V := V)
      (suffix := suffix) (pubFamily := pubFamily) hLayout P lam C (fun s => nativeOutputWord width (some s))
      (protocolNativePristineRankedRosterTape lam C (offset (commonInput lam C)).length roster) reference q Result true retainWitness)
    (advice : RSPPreparedSourceAdvice S p.security p.depth (V.msgBound (commonInput lam C)))
    (hCode : p.evalCode = sourceCircuit.code) {packetSize data gates reports : ℕ}
    (hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports)
    (hReport : reports ≤ V.msgBound (commonInput lam C)) (hNine : 9 ≤ V.msgBound (commonInput lam C))
    (cell : NativeSourcePristineGraphRawCell (S := S) P p (rspAttemptCount p.calibration (K lam C) p.defect)
      (K lam C) (M lam C) hK hSize (fun _ => default) reference T f)
    (hSmall : cell.minority ≤ cutoff lam C)
    (hReject : ¬ cell.originalSectorPass p.modes majority word neg q) :
    cell.eval (protocolNativePristineRankedProfileRawReader (S := S) front prior V (pubFamily lam C) b lam C P
      (suffix (commonInput lam C)).length (offset (commonInput lam C)).length p hK hSize reference width T f
      majority q word neg profile) = 0 := by
  let x := commonInput lam C
  let boundary := (offset x).length
  let suffixCap := (suffix x).length
  let source := pubFamily lam C
  let rankRead (r : Roster lam C) :=
    protocolNativePristineRankedRosterRawReader (S := S) front prior V source b lam C P
      suffixCap boundary p hK hSize reference width T f majority q word neg r
  let value (r : Roster lam C) (o : Qubits width) :=
    if protocolNativePristineRankedRosterProfile source b lam C suffixCap boundary T r = profile then
      (cell.eval (rankRead r)) o else 0
  have hModeLen : p.modes.length = K lam C := by
    have valid : p.Valid := hp.symm ▸ protocolPreparationFrontSetup_valid source b lam C suffixCap
      (protocolRosterPlansFromTape lam C boundary referenceTape)
    exact valid.2.2.2.2.trans hK.symm
  have hZero (r : Roster lam C) (o : Qubits width) : value r o = 0 := by
    let tape := protocolNativePristineRankedRosterTape lam C boundary r
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let book := protocolPreparationFrontSetup source b lam C suffixCap plans
    have hGeo := protocolRosterPlansFromTape_geometry lam C boundary tape
    have hSide := (protocolPreparationPublicSetup_sameSizes source b lam C suffixCap plans hGeo).1
    have hBook : book.modes.length = K lam C :=
      (protocolPreparationFrontSetup_valid source b lam C suffixCap plans).2.2.2.2.trans
        (congrArg (fun k : ℕ => k*k) hSide).symm
    have hOff : ¬ cell.originalSectorPass book.modes majority word neg q :=
      fun h => hReject ((cell.originalSectorPass_modeBook p.modes book.modes hModeLen hBook majority word neg q).mpr h)
    have noOutput : (cell.eval (rankRead r)) o = 0 :=
      protocolNativePristineRankedRosterRawReader_rejected (S := S) (V := V) hLayout P lam C referenceTape
        p hK hSize hp reference width T f majority q word neg r Result (hRecorded r)
        advice hCode hPackets hReport hNine cell hSmall hOff o
    simp only [value,noOutput,ite_self]
  funext o
  simp only [NativeSourcePristineGraphRawCell.eval,protocolNativePristineRankedProfileRawReader,
    Pi.smul_apply,Finset.sum_apply,ite_apply,Pi.zero_apply]
  change ((Fintype.card (Roster lam C) : ℂ)⁻¹ • ∑ r : Roster lam C, value r o) = 0
  simp only [hZero,Finset.sum_const_zero,smul_zero]

end QSampVerif.HNTest.NativeMeasurement
