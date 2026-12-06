import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphCommonSourcePath
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedReferenceInput
import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourcePauliReplay
import Theorems.Lem_QSampVerif_ProtocolNativePristinePauliSectors

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 13800
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel Distillation
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

/-- The active clear ket of the original provider is the current
roster's own clear graph product, with the supplied exact spectator. -/
theorem protocolNativeGraphSourceCanonicalClear {R : Type*}
    (source : PublicSource) (b lam : ℕ) (C : TargetCircuit) (suffixCap : ℕ)
    (plans : List MBQCCopyPlan) (modes : List RSPComputationMode)
    (hModes : modes = (protocolPreparationFrontSetup source b lam C suffixCap plans).modes) (η : R → ℂ) :
    let ψ (u : Qubits (mbqcPlanVertices plans)) := ∏ j : Fin (mbqcPlanVertices plans),
      (computationSiteLabel ((modes.getD j.val .computational).axis 0) false).unpadded (u j)
    let E := mbqcOriginalRosterInputEquiv plans R
    (fun u : MBQCOriginalRosterBasis plans R 0 => ψ (E u).1 * η (E u).2) =
      mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput plans) η := by
  subst modes
  exact protocolPreparationFrontSetup_graphClear source b lam C suffixCap plans η

namespace NativeSourcePristineGraphRawCell

variable {S : QFHEScheme} {P : Prover} {p : RSPPublicSetup} [NeZero p.side] {N K m : ℕ}
    {hK : K = p.side*p.side} {hSize : m ≤ p.side*p.side} {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth}
    {reference : Question 9} {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}

private abbrev Workspace := Qubits P.n × (RSPTagVertex p.side × Fin 8 → Bool)

/-- The copied source labels and original low raw operators at the
canonical graph cut, with the roster's actual baseline request. -/
def originalGraphHistory (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (modes : List RSPComputationMode) (hModes : modes.length = K) :
    NativeSourceOrientationHistory S p.security p.depth P.n p.side (fun i => NativeSourceMarkedSideKrausIndex S p.security p.depth
      (nativeOriginalRetainedStep P cell.windows false i.val)) :=
  let data := cell.2.2
  let input := amplitudeDensity (zeroState P.n)
  let positive : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
  {(cell.originalBase modes).orientationHistory (r := p.side) cell.2.1 (cell.originalBase_retained modes hModes)
    input positive false with copied := data.2.2.2.2.2.1}

/-- The unused pristine first replies in the canonical graph provider
are shared on the exact original square positions. -/
abbrev OriginalGraphUnused (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f) :=
  {j : Fin (p.side*p.side-m) // nativeSourceGraphPrefixAddresses hSize (.inr j) ∉ cell.marked} → Bool

/-- The unused reply word reattaches each exact marked first reply
from the same original raw cell, using the same retained clock. -/
def originalGraphUnusedWord (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (modes : List RSPComputationMode) (replies : cell.OriginalGraphUnused) : Qubits (p.side*p.side-m) :=
  let address := nativeSourceGraphPrefixAddresses hSize
  let missing := Finset.univ.filter (fun i : Fin (p.side*p.side-m) => address (.inr i) ∈ cell.marked)
  let order := nativeSourcePristineRetainedOrder cell.pick cell.2.1
  let answer (j : ↥missing) :=
    let i := order (address (.inr j.val))
    nativeSourceLowActiveKeptLabel (cell.defects i) ((cell.originalBase modes).raw i).2 0
  let free (j : {i : Fin (p.side*p.side-m) // i ∉ missing}) :=
    replies ⟨j.val,by simpa only [missing,Finset.mem_filter,Finset.mem_univ,true_and] using j.property⟩
  nativeSourceComputationMarkedAnswers missing answer free

/-- The majority supplies the marked flags, and the original copied
flags determine every pristine orientation. -/
def originalGraphOrientation (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (majority : Bool) (v : RSPTagVertex p.side) : Bool :=
  if v ∈ cell.marked then majority else cell.2.2.2.2.2.2.2.1 (rspTagVertexOrder p.side v)

/-- The canonical provider's supplied orientation has the same
flags as the original packed cell. -/
theorem originalGraphOrientation_eq_provider (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (modes : List RSPComputationMode) (hModes : modes.length = K) (majority : Bool) :
    let history := cell.originalGraphHistory modes hModes
    (if majority then history.graphBankOrientation cell.marked true else history.orientation cell.marked) =
      cell.originalGraphOrientation majority := by
  intro history
  funext v
  cases majority <;> by_cases h : v ∈ cell.marked <;>
    simp only [h,originalGraphOrientation,NativeSourceOrientationHistory.graphBankOrientation,
      NativeSourceOrientationHistory.orientation,Bool.false_eq_true,if_true,if_false] <;> rfl

/-- The original raw marked first replies are independent of the
mode book installed in the request field. -/
theorem originalGraphUnusedWord_modeBook (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (left right : List RSPComputationMode) (replies : cell.OriginalGraphUnused) :
    cell.originalGraphUnusedWord left replies = cell.originalGraphUnusedWord right replies := rfl

/-- The exact canonical provider's unused original register. -/
def originalGraphSpectator (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (modes : List RSPComputationMode) (hModes : modes.length = K) (majority : Bool)
    (replies : cell.OriginalGraphUnused) : Qubits (p.side*p.side-m) × Workspace (P := P) (p := p) → ℂ :=
  let X := cell.originalGraphHistory modes hModes
  let tags := cell.2.2.2.2.2.2.2.2
  let labels := nativeSourceGraphSpectatorLabelCompletion hSize (X.graphLabels cell.marked tags)
    (cell.originalGraphUnusedWord p.modes replies)
  let η := nativeSourceGraphSpectatorKet hSize cell.marked (cell.originalGraphOrientation majority)
    labels (zeroState P.n)
  if majority then star η else η

/-- Identify the complete spectator expression produced by the
original canonical provider with the same carried source reference. -/
theorem originalGraphSpectator_eq_provider (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (modes : List RSPComputationMode) (hModes : modes.length = K) (majority : Bool) (replies : cell.OriginalGraphUnused) :
    let X := cell.originalGraphHistory modes hModes
    let tags := cell.2.2.2.2.2.2.2.2
    let orientation := if majority then X.graphBankOrientation cell.marked true else X.orientation cell.marked
    let labels := nativeSourceGraphSpectatorLabelCompletion hSize (X.graphLabels cell.marked tags)
      (cell.originalGraphUnusedWord modes replies)
    let η := nativeSourceGraphSpectatorKet hSize cell.marked orientation labels (zeroState P.n)
    (if majority then star η else η) = cell.originalGraphSpectator modes hModes majority replies := by
  intro X tags orientation labels η
  let build (s : RSPTagVertex p.side → Bool) (word : Qubits (p.side*p.side-m)) :=
    let label := nativeSourceGraphSpectatorLabelCompletion hSize (X.graphLabels cell.marked tags) word
    let vector := nativeSourceGraphSpectatorKet hSize cell.marked s label (zeroState P.n)
    if majority then star vector else vector
  exact congrArg₂ build (cell.originalGraphOrientation_eq_provider modes hModes majority)
    (cell.originalGraphUnusedWord_modeBook modes p.modes replies)

/-- At the same unused first replies, two original mode books on the
same physical square supply exactly the same oriented spectator. -/
theorem originalGraphSpectator_modeBook (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (left right : List RSPComputationMode) (hLeft : left.length = K) (hRight : right.length = K)
    (hTail : left.drop m = right.drop m) (majority : Bool) (replies : cell.OriginalGraphUnused) :
    cell.originalGraphSpectator left hLeft majority replies = cell.originalGraphSpectator right hRight majority replies := by
  let word := cell.originalGraphUnusedWord p.modes replies
  let orient := cell.originalGraphOrientation majority
  have hExact := cell.originalBase_spectator left right hLeft hRight hTail word orient
  unfold originalGraphSpectator
  exact congrArg (fun η : Qubits (p.side*p.side-m) × Workspace (P := P) (p := p) → ℂ =>
    if majority then star η else η) hExact

/-- Every original unused first reply word carries a unit spectator. -/
theorem originalGraphSpectator_mass (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (modes : List RSPComputationMode) (hModes : modes.length = K) (majority : Bool) (replies : cell.OriginalGraphUnused) :
    bornWeight (cell.originalGraphSpectator modes hModes majority replies) = 1 := by
  let X := cell.originalGraphHistory modes hModes
  let labels := nativeSourceGraphSpectatorLabelCompletion hSize (X.graphLabels cell.marked cell.2.2.2.2.2.2.2.2)
    (cell.originalGraphUnusedWord p.modes replies)
  exact nativeSourceGraphSpectatorKet_oriented_weight hSize cell.marked (cell.originalGraphOrientation majority)
    labels (zeroState P.n) (bornWeight_zeroState _) majority

/-- Each canonical provider's minority set is exactly the common
copied-orientation minority set, including the conjugated sector. -/
theorem originalGraphMinority_modeBook (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (modes : List RSPComputationMode) (hModes : modes.length = K) (majority : Bool) :
    nativeSourceMinoritySites p.side cell.marked (cell.originalGraphOrientation majority) =
      nativeSourceMinoritySites p.side cell.marked (nativeSourceCopiedOrientation cell.marked cell.2.2.2.2.2.2.2.1) := by
  let X := cell.originalGraphHistory modes hModes
  have hProvider := cell.originalGraphOrientation_eq_provider modes hModes majority
  calc
    _ = nativeSourceMinoritySites p.side cell.marked
        (if majority then X.graphBankOrientation cell.marked true else X.orientation cell.marked) :=
      congrArg (nativeSourceMinoritySites p.side cell.marked) hProvider.symm
    _ = _ := by
      cases majority
      · rfl
      · exact QSampVerif.HNTest.NativeMeasurement.NativeSourceOrientationHistory.graphBankOrientation_minoritySites X cell.marked true

/-- The original graph's ciphertext normalization uses the same
minority count as the cutoff of its shared raw source cell. -/
theorem originalGraphMinority_count (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (modes : List RSPComputationMode) (hModes : modes.length = K) (majority : Bool) :
    (nativeSourceMinoritySites p.side cell.marked (cell.originalGraphOrientation majority)).card = cell.minority :=
  (congrArg Finset.card (cell.originalGraphMinority_modeBook modes hModes majority)).trans
    (nativeSourceMinoritySites_card p.side cell.marked _)

/-- The provider's exact minority Pauli table uses the common ordered
source addresses, independently of its roster's mode book. -/
theorem originalGraphPauli_modeBook (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (modes : List RSPComputationMode) (hModes : modes.length = K)
    (majority : Bool) {t : ℕ} (q : Fin t → Fin 4) :
    let X := cell.originalGraphHistory modes hModes
    let M := nativeSourceMinoritySites p.side cell.marked
      (if majority then X.graphBankOrientation cell.marked true else X.orientation cell.marked)
    let shared := nativeSourceMinoritySites p.side cell.marked
      (nativeSourceCopiedOrientation cell.marked cell.2.2.2.2.2.2.2.1)
    ∀ (hM : M.card ≤ t) (hShared : shared.card ≤ t), M.card = shared.card ∧
      nativeSourcePauliReadoutWord M hM q = nativeSourcePauliReadoutWord shared hShared q := by
  intro X M shared hM hShared
  have hProvider := cell.originalGraphOrientation_eq_provider modes hModes majority
  have h := (congrArg (nativeSourceMinoritySites p.side cell.marked) hProvider).trans
    (cell.originalGraphMinority_modeBook modes hModes majority)
  exact ⟨congrArg Finset.card h,nativeSourcePauliReadoutWord_congr hM hShared q h⟩

/-- Both prior logs give the same Bell response operator and verdict
on each complete original reply at the majority's physical clock. -/
theorem originalGraphBell_modeBook (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (left right : List RSPComputationMode) (hLeft : left.length = K) (hRight : right.length = K)
    (majority : Bool) (cap : ℕ) :
    let r := p.side
    let tags := cell.2.2.2.2.2.2.2.2
    let L := ((cell.originalBase left).log left.length).withCheckedTags r cell.marked tags
    let R := ((cell.originalBase right).log right.length).withCheckedTags r cell.marked tags
    let graphProver : Prover := ⟨P.n,if majority then P.conjugated.steps else P.steps⟩
    let bell := graphProver.steps[2*N]?
    ∀ a : Outcome bell,
      responseKraus bell ((rspVerifierTagMessage r L).take cap) a =
        responseKraus bell ((rspVerifierTagMessage r R).take cap) a ∧
      rspTagReplyAccepted r L ((reply bell a).take cap) = rspTagReplyAccepted r R ((reply bell a).take cap) := by
  intro r tags L R graphProver bell a
  have h := cell.originalBase_checkedBell left right hLeft hRight
  have hCount (modes : List RSPComputationMode) (hModes : modes.length = K) :
      ((cell.originalBase modes).log modes.length).withCheckedTags r cell.marked tags =
        ((cell.originalBase modes).log (r*r)).withCheckedTags r cell.marked tags :=
    congrArg (fun n => ((cell.originalBase modes).log n).withCheckedTags r cell.marked tags) (hModes.trans hK)
  let answer := (reply bell a).take cap
  let message (log : RSPAttemptLog) := rspVerifierTagMessage r log
  let check (log : RSPAttemptLog) := rspTagReplyAccepted r log answer
  have hMsg : message L = message R := (congrArg message (hCount left hLeft)).trans
    (h.2.1.symm.trans (congrArg message (hCount right hRight)).symm)
  have hCheck : check L = check R := (congrArg check (hCount left hLeft)).trans
    ((h.2.2.2 answer).symm.trans (congrArg check (hCount right hRight)).symm)
  exact ⟨congrArg (fun msg => responseKraus bell (msg.take cap) a) hMsg,hCheck⟩

end NativeSourcePristineGraphRawCell

/-- Passing from the shared square to the exact original mode book
preserves the spectator and orientation, with only the chronological
index casts induced by the original mode and graph widths. -/
theorem nativeSourcePristineGraphRawCell_originalBook_graphFactors {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hm : m = m') (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f) (majority : Bool) :
    let actual := nativeSourcePristineGraphRawCell_originalBook P p hN hm hK hSize modes hModes cipher reference T f cell
    HEq (actual.originalGraphSpectator modes rfl majority) (cell.originalGraphSpectator modes hModes majority) ∧
      actual.originalGraphOrientation majority = cell.originalGraphOrientation majority := by
  intro actual
  subst N'
  subst m'
  cases hModes
  exact ⟨HEq.rfl,rfl⟩

end

end QSampVerif.HNTest.NativeMeasurement
