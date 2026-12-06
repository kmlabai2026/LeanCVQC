import Theorems.Lem_QSampVerif_ProtocolNativePristineCanonicalRawCoordinates
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphSourceBell
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphSourceSpectator
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphCanonicalCoefficient

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12800
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

namespace NativeSourcePristineGraphRawCell

variable {S : QFHEScheme} {P : Prover} {p : RSPPublicSetup} [NeZero p.side] {N K m : ℕ}
    {hK : K = p.side*p.side} {hSize : m ≤ p.side*p.side} {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth}
    {reference : Question 9} {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}

/-- The physical source data of a packed raw profile use the exact
original keep clock and marked schedule. -/
abbrev pick (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f) :=
  nativeSourcePristineGraphPick p N K cipher cell.1

abbrev windows (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f) :=
  rspSourceKeepWindows cell.pick (p.side*p.side) N

/-- The same original marked defect family is used by every mode book. -/
noncomputable def defects (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (i : Fin cell.windows.before.length) : Option SourceDefectFamily :=
  if h : Fin.cast (cell.2.1.trans hK.symm) i ∈ T then some (f ⟨Fin.cast (cell.2.1.trans hK.symm) i,h⟩) else none

abbrev marked (_cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f) :=
  T.map ((rspTagVertexOrder p.side).trans (finCongr hK.symm)).symm.toEmbedding

/-- The canonical baseline request uses zero graph axis tickets and
keeps the actual outside axes and tag preparation tickets. -/
def baselineCoins (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f) :
    ℕ → RSPAttemptCoins S p.security p.depth p.bits :=
  let clock := nativeSourcePristineGraphClock p N K m cell.pick hK hSize cell.2.1
  let data := cell.2.2
  let outside := data.1
  let outTags := data.2.2.1
  let unchecked := data.2.2.2.1
  let e := nativeSourcePristineAttemptEmbedding cell.marked cell.pick N cell.2.1
  let axes := (nativeSourceComputationTicketSplit clock).symm ((fun _ _ => false),outside)
  let chart := nativeSourcePristineLabelEquiv p.side cell.marked
  let tags := (nativeSourceExactTagTicketSplit e).symm
    ((fun v => (chart.symm (((fun _ => ((Z,false),(Z,false))),unchecked),fun _ => false) v).1),outTags)
  rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N (fun j => (cell.1 j,axes j)) tags) cipher

/-- The source path before reticketing is read once from the original
packed raw coordinates. Only its request field uses the roster's
private mode book. -/
def originalBase (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (modes : List RSPComputationMode) : NativeSourceLowFixedPath P S p.security p.depth cell.windows cell.defects :=
  let request := rspIndexedRequest p.calibration p.defect modes (cell.baselineCoins (S := S))
  let data := cell.2.2
  let tail := data.2.2.2.2.1
  let unchecked := data.2.2.2.1
  let split := nativeSourceLowWindowLabelsSplit P S p.security p.depth cell.windows reference cell.defects
  let hMarked := (nativeSourceLowCanonicalGraphFamily (d := T.card+1) cell.pick hK cell.2.1 T (Nat.lt_succ_self _) f).2.1
  let pristine := nativeSourceLowFreshLabelsPristineOfOrder cell.marked (nativeSourcePristineRetainedOrder cell.pick cell.2.1)
    cell.defects hMarked
  let chart := nativeSourcePristineLabelEquiv p.side cell.marked
  let values := chart.symm (((fun _ => ((Z,false),(Z,false))),unchecked),fun _ => false)
  let fresh := pristine.symm (fun v => (values v).2)
  ⟨request,sourceFirstDecoder p.evalCode,nativeSourceWindowKeptAnchor (N := N) cell.windows (fun _ => 0),reference,
    split.symm (data.2.1,fresh),tail⟩

/-- Installing a second exact private mode book preserves the entire
raw source path except its physical request field. -/
theorem originalBase_replaceModeBook (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (left right : List RSPComputationMode) :
    cell.originalBase right = {cell.originalBase left with request := (cell.originalBase right).request} := rfl

/-- The complete baseline tape has the same physical keep decisions
on each actual mode book of the common source width. -/
theorem baselineCoins_pick (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (modes : List RSPComputationMode) (hModes : modes.length = K) :
    rspIndexedChoice p.calibration modes.length p.defect cell.baselineCoins = cell.pick := by
  let clock := nativeSourcePristineGraphClock p N K m cell.pick hK hSize cell.2.1
  let data := cell.2.2
  let axes := (nativeSourceComputationTicketSplit clock).symm ((fun _ _ => false),data.1)
  let e := nativeSourcePristineAttemptEmbedding cell.marked cell.pick N cell.2.1
  let chart := nativeSourcePristineLabelEquiv p.side cell.marked
  let tags := (nativeSourceExactTagTicketSplit e).symm
    ((fun v => (chart.symm (((fun _ => ((Z,false),(Z,false))),data.2.2.2.1),fun _ => false) v).1),data.2.2.1)
  have hComp := (nativeSourceOriginalComputationSetup_controls cell.1 axes (fun _ _ => false) tags cipher
    p.calibration p.defect modes).1
  have hTags := (nativeSourceOriginalTagSetup_controls (fun i => (cell.1 i,fun _ => false)) tags (fun _ _ => Z) cipher
    p.calibration p.defect modes).1
  exact hComp.trans (hTags.trans (congrArg (fun k => rspIndexedChoice p.calibration k p.defect
    (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N (fun i => (cell.1 i,fun _ => false)) (fun _ _ => Z)) cipher)) hModes))

/-- The baseline original verifier log retains its whole observed
source square under every actual private mode book. -/
theorem originalBase_retained (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (modes : List RSPComputationMode) (hModes : modes.length = K) :
    p.side*p.side ≤ ((cell.originalBase modes).log (p.side*p.side)).retained.length := by
  let source := cell.originalBase modes
  have hPick : sourceRequestPrepares source.request = cell.pick :=
    (nativeSourceIndexedRequest_prepares p.calibration p.defect modes cell.baselineCoins).trans (cell.baselineCoins_pick modes hModes)
  have hSch := rspSourceKeepWindows_spec cell.pick (p.side*p.side) N
  have hKeep : cell.windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares source.request) (p.side*p.side) N := by
    rw [hPick]
    exact hSch.1
  exact ((source.retained_length (p.side*p.side) N hSch.2 hKeep).trans cell.2.1).ge

/-- The original Bell round has the same score, query and checked
private tag data at both books of a single packed source cell. -/
theorem originalBase_checkedBell (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (left right : List RSPComputationMode) (hLeft : left.length = K) (hRight : right.length = K) :
    let r := p.side
    let tags := cell.2.2.2.2.2.2.2.2
    let leftLog := ((cell.originalBase left).log (r*r)).withCheckedTags r cell.marked tags
    let rightLog := ((cell.originalBase right).log (r*r)).withCheckedTags r cell.marked tags
    rspAttemptChecks p.calibration p.defect (r*r) rightLog = rspAttemptChecks p.calibration p.defect (r*r) leftLog ∧
      rspVerifierTagMessage r rightLog = rspVerifierTagMessage r leftLog ∧
      rspTagPrivateLabel r rightLog = rspTagPrivateLabel r leftLog ∧
      ∀ raw, rspTagReplyAccepted r rightLog raw = rspTagReplyAccepted r leftLog raw := by
  intro r tags leftLog rightLog
  have onSchedule (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits)
      (pick : ℕ → Bool) (hPick : rspIndexedChoice p.calibration left.length p.defect coins = pick) :
      let windows := rspSourceKeepWindows pick (r*r) N
      ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
        (a : NativeSourceLowFixedPath P S p.security p.depth windows family) (full : windows.before.length = r*r)
        (hReq : a.request = rspIndexedRequest p.calibration p.defect left coins),
      let b := {a with request := rspIndexedRequest p.calibration p.defect right coins}
      let u := (a.log (r*r)).withCheckedTags r cell.marked tags
      let v := (b.log (r*r)).withCheckedTags r cell.marked tags
      rspAttemptChecks p.calibration p.defect (r*r) v = rspAttemptChecks p.calibration p.defect (r*r) u ∧
        rspVerifierTagMessage r v = rspVerifierTagMessage r u ∧
        rspTagPrivateLabel r v = rspTagPrivateLabel r u ∧
        ∀ raw, rspTagReplyAccepted r v raw = rspTagReplyAccepted r u raw := by
    subst pick
    intro windows family a full hReq b u v
    exact NativeSourceLowFixedPath.originalRankedModeRequest_checkedBell (N := N) P p.calibration p.defect
      left right coins (hLeft.trans hRight.symm) a full hReq cell.marked tags
  exact onSchedule cell.baselineCoins cell.pick (cell.baselineCoins_pick left hLeft) (cell.originalBase left) cell.2.1 rfl

/-- The two actual books compare their guarded decoder amplitudes on
the literal original packed source schedule. -/
theorem originalBase_coefficients (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (left right : List RSPComputationMode) (hLeft : left.length = K) (hRight : right.length = K)
    (hTail : left.drop m = right.drop m) :
    OriginalCanonicalGraphCoefficientAgreement (N := N) (m := m) (r := p.side) P p.calibration p.defect left right
      cell.baselineCoins cell.pick (p.side*p.side) :=
  originalCanonicalGraphCoefficient_agrees_onSchedule P p.calibration p.defect left right cell.baselineCoins
    (hLeft.trans hRight.symm) hTail cell.pick (p.side*p.side) (cell.baselineCoins_pick left hLeft) (hLeft.trans hK)

/-- For a fixed unused reply and a fixed original sign orientation,
the actual packed source cell carries the same spectator under every
ranked roster's original mode book. -/
theorem originalBase_spectator (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (left right : List RSPComputationMode) (hLeft : left.length = K) (hRight : right.length = K)
    (hTail : left.drop m = right.drop m) (word : Qubits (p.side*p.side-m)) (orient : RSPTagVertex p.side → Bool) :
    let data := cell.2.2
    let copied := data.2.2.2.2.2.1
    let tags := data.2.2.2.2.2.2
    let input := Distillation.amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let X := {(cell.originalBase left).orientationHistory cell.2.1 (cell.originalBase_retained left hLeft)
      input hInput false with copied := copied}
    let Y := {(cell.originalBase right).orientationHistory cell.2.1 (cell.originalBase_retained right hRight)
      input hInput false with copied := copied}
    nativeSourceGraphSpectatorKet hSize cell.marked orient
        (nativeSourceGraphSpectatorLabelCompletion hSize (X.graphLabels cell.marked tags) word) (zeroState P.n) =
      nativeSourceGraphSpectatorKet hSize cell.marked orient
        (nativeSourceGraphSpectatorLabelCompletion hSize (Y.graphLabels cell.marked tags) word) (zeroState P.n) := by
  intro data copied tags input hInput X Y
  exact NativeSourceLowFixedPath.originalRankedModeRequest_spectator_onSchedule (N := N) (r := p.side) (m := m)
    P p.calibration p.defect left right cell.baselineCoins (hLeft.trans hRight.symm) hTail (hLeft.trans hK) cell.pick
    (cell.baselineCoins_pick left hLeft)
    (cell.originalBase left) cell.2.1 rfl hSize (cell.originalBase_retained left hLeft)
    (cell.originalBase_retained right hRight) cell.marked tags input hInput copied orient word (zeroState P.n)

/-- The source stage selects its original majority, marked reply
word and minority Pauli sign on the common packed physical record. -/
def originalSector (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    {t : ℕ} (q : Fin t → Fin 4) : Bool × (↥T → Qubits 9) × Bool :=
  let copied := cell.2.2.2.2.2.2.2.1
  let orientation := nativeSourceCopiedOrientation cell.marked copied
  let source := cell.originalBase p.modes
  let markedWord (j : ↥T) :=
    let i := Fin.cast (hK.trans cell.2.1.symm) j.val
    nativeSourceLowActiveKeptLabel (cell.defects i) (source.raw i).2
  (nativeSourceMajority p.side cell.marked orientation,markedWord,
    decide (nativeSourceMinorityPauliSign (nativeSourceMinoritySites p.side cell.marked orientation) q = -1))

/-- The source score and the selected sign sector are common to all
private mode books. The private roster contributes only its own
admitted graph and suffix. -/
def originalSectorPass (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (modes : List RSPComputationMode) (majority : Bool) (word : ↥T → Qubits 9) (neg : Bool) {t : ℕ} (q : Fin t → Fin 4) : Prop :=
  cell.originalSector q = (majority,word,neg) ∧ rspAttemptChecks p.calibration p.defect (p.side*p.side)
    ((cell.originalBase modes).log (p.side*p.side)) = true

theorem originalSectorPass_modeBook (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (left right : List RSPComputationMode) (hLeft : left.length = K) (hRight : right.length = K)
    (majority : Bool) (word : ↥T → Qubits 9) (neg : Bool) {t : ℕ} (q : Fin t → Fin 4) :
    cell.originalSectorPass left majority word neg q ↔ cell.originalSectorPass right majority word neg q := by
  have h := (cell.originalBase_checkedBell left right hLeft hRight).1
  simp only [RSPAttemptLog.withCheckedTags_score] at h
  dsimp only [originalSectorPass]
  rw [h]

end NativeSourcePristineGraphRawCell

/-- Pasting a private mode book into the shared raw reader preserves
its baseline coins and source path, with the actual count casts only. -/
theorem nativeSourcePristineGraphRawCell_originalBook_base {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hm : m = m') (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f) :
    let actual := nativeSourcePristineGraphRawCell_originalBook P p hN hm hK hSize modes hModes cipher reference T f cell
    actual.baselineCoins = cell.baselineCoins ∧ HEq (actual.originalBase modes) (cell.originalBase modes) := by
  intro actual
  subst N'
  subst m'
  cases hModes
  exact ⟨rfl,HEq.rfl⟩

/-- The checked original source sector is preserved when its raw
record is transported into a roster's actual original mode book. -/
theorem nativeSourcePristineGraphRawCell_originalBook_sector {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hm : m = m') (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f)
    (majority : Bool) (word : ↥T → Qubits 9) (neg : Bool) {t : ℕ} (q : Fin t → Fin 4) :
    let actual := nativeSourcePristineGraphRawCell_originalBook P p hN hm hK hSize modes hModes cipher reference T f cell
    actual.originalSectorPass modes majority (nativeSourceCastFamilyReply hModes.symm T f word) neg q ↔
      cell.originalSectorPass modes majority word neg q := by
  intro actual
  subst N'
  subst m'
  cases hModes
  rfl

end

end QSampVerif.HNTest.NativeMeasurement
