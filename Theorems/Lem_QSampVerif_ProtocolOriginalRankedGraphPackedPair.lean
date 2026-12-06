import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphSourceFactors
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphSourcePair
import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceRecordedArm
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedCommonPairCell

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel RSPMBQCSharedReplay
open NativeLabel.MarkedSourcePrepass
open Distillation CCZInjection MBQCPadWord
open scoped Classical Matrix

noncomputable section

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ
private abbrev Ref (r m : ℕ) (S : Type*) := Qubits (r*r-m) × S
private abbrev Workspace (P : Prover) (r : ℕ) := Qubits P.n × (RSPTagVertex r × Fin 8 → Bool)
private abbrev Seed (p : List MBQCCopyPlan) := (Fin (mbqcPlanVertices p) → Key) × Qubits (mbqcPlanVertices p)
private abbrev Source (P : Prover) (r : ℕ) (S : Type*) := Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × S) ℂ
private abbrev ActualSide (P : Prover) (r : ℕ) (p : List MBQCCopyPlan) (S : Type*) :=
  MBQCOriginalRosterCoherentSide P.n p (Ref r (mbqcPlanVertices p) S) 0

/-- The literal canonical source Fourier arm, including that roster's
Bell response, minority normalization, clear source product and
actual marked-key guard. -/
def originalGraphCanonicalRecordedSide {S : Type*} [Fintype S] {P : Prover} {r : ℕ} [NeZero r]
    (source : PublicSource) (b lam : ℕ) (C : TargetCircuit) (suffixCap : ℕ)
    (plans : List MBQCCopyPlan) (fit : mbqcPlanVertices plans ≤ r*r)
    (marks : Finset (Fin (r*r))) (equatorial : Fin (r*r) → Prop)
    (H : Den P) (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4) (count bound : ℕ)
    (η : Ref r (mbqcPlanVertices plans) S → ℂ)
    (K : OriginalGraphSourceLabels plans fit marks equatorial → Source P r S)
    (allow : OriginalGraphSourceLabels plans fit marks equatorial → Prop)
    (ν : OriginalGraphSourceLabels plans fit marks equatorial) : ActualSide P r plans S :=
  let Book := protocolPreparationFrontSetup source b lam C suffixCap plans
  let E := mbqcOriginalRosterInputEquiv plans (Ref r (mbqcPlanVertices plans) S)
  let ψ (bits : Qubits (mbqcPlanVertices plans)) := ∏ j : Fin (mbqcPlanVertices plans),
    (computationSiteLabel ((Book.modes.getD j.val .computational).axis 0) false).unpadded (bits j)
  let clear (z : MBQCOriginalRosterBasis plans (Ref r (mbqcPlanVertices plans) S) 0) := ψ (E z).1 * η (E z).2
  let left a := if allow a then H * protocolNativeGraphSourceEntryCipher plans fit conjugate pauli count bound (K a) else 0
  mbqcOriginalRosterSourceFourierSide
    (mbqcOriginalGraphMarkedEmbedding plans (originalGraphSourceEquator plans fit marks equatorial))
    (mbqcOriginalGraphMarkedEmbedding plans (originalGraphSourceComp plans fit marks equatorial)) left clear ν

/-- The common spectator chart produces the literal canonical arm
on its original roster after the one exact graph width cast. -/
theorem originalGraphSourceCommonSide_recorded_width {S : Type*} [Fintype S] {P : Prover} {r m : ℕ} [NeZero r]
    (source : PublicSource) (b lam : ℕ) (C : TargetCircuit) (suffixCap : ℕ)
    (plans : List MBQCCopyPlan) (hm : m = mbqcPlanVertices plans) (fit : m ≤ r*r)
    (marks : Finset (Fin (r*r))) (equatorial : Fin (r*r) → Prop)
    (H : Den P) (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4) (count bound : ℕ) (η : Ref r m S → ℂ)
    (K : OriginalGraphSourceLabels plans (hm ▸ fit) marks equatorial → Source P r S)
    (allow : OriginalGraphSourceLabels plans (hm ▸ fit) marks equatorial → Prop)
    (ν : OriginalGraphSourceLabels plans (hm ▸ fit) marks equatorial) :
    let castRef := Equiv.cast (congrArg (fun k => Ref r k S) hm)
    cast (congrArg (fun k => MBQCOriginalRosterCoherentSide P.n plans (Ref r k S) 0) hm)
      (originalGraphSourceCommonSide plans hm fit marks equatorial H conjugate pauli count bound η
        (fun a => if allow a then K a else 0) ν) =
      originalGraphCanonicalRecordedSide source b lam C suffixCap plans (hm ▸ fit) marks equatorial H conjugate pauli
        count bound (η ∘ castRef.symm) K allow ν := by
  intro castRef
  subst m
  exact originalGraphSourceCommonSide_recorded source b lam C suffixCap plans fit marks equatorial H conjugate pauli count bound
    η K allow ν

private theorem originalGraphRecordedObserver_commonWidth {A O S : Type*}
    [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S] {r m stop : ℕ} [NeZero r]
    {P : Prover} {front prior V : ClassicalVerifier} {lam : ℕ} {C : TargetCircuit} {decode : Str → Option O}
    {plans : List MBQCCopyPlan} (hm : m = mbqcPlanVertices plans)
    {columns : ∀ i : Fin plans.length, 0 < plans[i].shape.columns} {witness : Seed plans → Str × Transcript}
    {log : RSPAttemptLog} {selected : A ↪ Rows plans}
    {read : Outcome P.steps[stop]? → Path P (stop+1) (mbqcPlanEdgeRounds plans) →
      Path P (stop+1+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum →
      (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ)}
    (hRead : protocolNativeGraphOriginalRecordedObserverSupported (Ref := Ref r (mbqcPlanVertices plans) S)
      front prior V P lam C stop r decode plans columns witness log selected read) :
    protocolNativeGraphOriginalRecordedObserverSupported (Ref := Ref r m S)
      front prior V P lam C stop r decode plans columns witness log selected read := by
  subst m
  exact hRead

namespace NativeSourcePristineGraphRawCell

variable {S : QFHEScheme} {P : Prover} {p : RSPPublicSetup} [NeZero p.side] {N K m : ℕ}
    {hK : K = p.side*p.side} {hSize : m ≤ p.side*p.side} {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth}
    {reference : Question 9} {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}

/-- The checked log at the exact original Bell clock. -/
def originalGraphPriorLog (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (modes : List RSPComputationMode) : RSPAttemptLog :=
  ((cell.originalBase modes).log modes.length).withCheckedTags p.side cell.marked cell.2.2.2.2.2.2.2.2

/-- The common words for the original minority orientations and hence
for the physical input Pauli operators before the first graph cut. -/
def originalGraphMinority (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f) :
    Finset (RSPTagVertex p.side) :=
  nativeSourceMinoritySites p.side cell.marked (nativeSourceCopiedOrientation cell.marked cell.2.2.2.2.2.2.2.1)

theorem originalGraphMinority_card (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f) :
    cell.originalGraphMinority.card = cell.minority :=
  nativeSourceMinoritySites_card p.side cell.marked _

end NativeSourcePristineGraphRawCell

/-- Extend the two actual canonical source arms on an original
physical graph record. The private roster's original clear product,
checked Bell reply and coherent minority source factors are fixed by
the packed source cell. Only agreement of the guarded coefficients
needs to be supplied when the private roster is active. -/
theorem originalRankedGraphSourcePackedPair_valid {S : QFHEScheme} {P : Prover} {p : RSPPublicSetup} [NeZero p.side]
    {N K m : ℕ} {hK : K = p.side*p.side} {fit : m ≤ p.side*p.side} {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth}
    {reference : Question 9} {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}
    {A O : Type*} [Fintype O] [DecidableEq O] {front prior V : ClassicalVerifier} {decode : Str → Option O}
    (raw : NativeSourcePristineGraphRawCell P p N K m hK fit cipher reference T f)
    (source : PublicSource) (b lam : ℕ) (C : TargetCircuit) (suffixCap : ℕ)
    {plans₁ plans₂ : List MBQCCopyPlan} (geometry : plans₁.map MBQCCopyPlan.dimensions = plans₂.map MBQCCopyPlan.dimensions)
    (hp : m = mbqcPlanVertices plans₁) (hq : m = mbqcPlanVertices plans₂)
    (majority : Bool) {t : ℕ} (pauliBits : Fin t → Fin 4) (hSmall : raw.minority ≤ t)
    (unused : raw.OriginalGraphUnused) (equatorial : Fin (p.side*p.side) → Prop) :
    let r := p.side
    let input := commonInput lam C
    let stop := 2*N
    let prover : Prover := ⟨P.n,if majority then P.conjugated.steps else P.steps⟩
    let bell := prover.steps[stop]?
    let Sref := Workspace P r
    let common := Ref r m Sref
    let marks := raw.marked.map (rspTagVertexOrder r).toEmbedding
    let modes₁ := (protocolPreparationFrontSetup source b lam C suffixCap plans₁).modes
    let modes₂ := (protocolPreparationFrontSetup source b lam C suffixCap plans₂).modes
    ∀ (hModes₁ : modes₁.length = K) (hModes₂ : modes₂.length = K) (_hTail : modes₁.drop m = modes₂.drop m)
      (master : MBQCOriginalRankedGraphRecord prover plans₁ common (front.msgBound input) (stop+1))
      (a : Outcome bell),
    let Labels₁ := OriginalGraphSourceLabels plans₁ (hp ▸ fit) marks equatorial
    let Labels₂ := OriginalGraphSourceLabels plans₂ (hq ▸ fit) marks equatorial
    ∀ (K₁ K₂ : Labels₁ → Source P r Sref) (L₁ L₂ : Labels₂ → Source P r Sref)
      (guard₁ guard₂ : Labels₁ → Prop) (allow₁ allow₂ : Labels₂ → Prop)
      (ν ω : Labels₁)
      (columns : ∀ i : Fin plans₂.length, 0 < plans₂[i].shape.columns) (selected : A ↪ Rows plans₂)
      (active : Bool) (witness : Seed plans₂ → Str × Transcript)
      (read : Outcome bell → Path prover (stop+1) (mbqcPlanEdgeRounds plans₂) →
        Path prover (stop+1+mbqcPlanEdgeRounds plans₂) (mbqcOriginalTerminalSizes plans₂).sum →
          (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ)),
    let log₁ := raw.originalGraphPriorLog modes₁
    let log₂ := raw.originalGraphPriorLog modes₂
    let H₁ := responseKraus bell ((rspVerifierTagMessage r log₁).take (V.msgBound input)) a
    let H₂ := responseKraus bell ((rspVerifierTagMessage r log₂).take (V.msgBound input)) a
    let η₁ := raw.originalGraphSpectator modes₁ hModes₁ majority unused
    let η₂ := raw.originalGraphSpectator modes₂ hModes₂ majority unused
    let pauli := nativeSourcePauliReadoutWord raw.originalGraphMinority (raw.originalGraphMinority_card.trans_le hSmall) pauliBits
    let rightHistory := raw.originalGraphHistory modes₂ hModes₂
    let rightMinor := nativeSourceMinoritySites r raw.marked
      (if majority then rightHistory.graphBankOrientation raw.marked true else rightHistory.orientation raw.marked)
    let rightSmall : rightMinor.card ≤ t := by
      have h := (congrArg (nativeSourceMinoritySites r raw.marked)
        (raw.originalGraphOrientation_eq_provider modes₂ hModes₂ majority)).trans
        (raw.originalGraphMinority_modeBook modes₂ hModes₂ majority)
      exact ((congrArg Finset.card h).trans raw.originalGraphMinority_card).trans_le hSmall
    let rightPauli := nativeSourcePauliReadoutWord rightMinor rightSmall pauliBits
    let K₁' (ν : Labels₁) := if guard₁ ν then K₁ ν else 0
    let K₂' (ν : Labels₁) := if guard₂ ν then K₂ ν else 0
    let L₁' (ν : Labels₂) := if allow₁ ν then L₁ ν else 0
    let L₂' (ν : Labels₂) := if allow₂ ν then L₂ ν else 0
    let PKey := originalGraphSourceWord plans₁ (hp ▸ fit) marks equatorial
    let QKey (key : Fin (mbqcPlanVertices plans₁) → Key) := originalGraphSourceWord plans₂ (hq ▸ fit) marks equatorial
      (key ∘ (finCongr (congrArg mbqcVertexCount geometry)).symm)
    (active = true → protocolNativeGraphOriginalRecordedObserverSupported (Ref := Ref r (mbqcPlanVertices plans₂) Sref)
      front prior V prover lam C stop r decode plans₂ columns witness log₂ selected read) →
    (active = true → ∀ key, K₁' (PKey key) = L₁' (QKey key) ∧ K₂' (PKey key) = L₂' (QKey key)) →
    ∃ (gL gR : Labels₂ → Source P r Sref) (EL ER : Labels₁ ≃ Labels₂),
      (active = true → gL = L₁' ∧ gR = L₂') ∧
      (∀ key, QKey key = EL (PKey key) ∧ QKey key = ER (PKey key)) ∧
      let src (plans : List MBQCCopyPlan) (h : m = mbqcPlanVertices plans) :=
        originalGraphSourceCommonSide plans h fit marks equatorial H₁ majority pauli raw.minority t η₁
      let left := src plans₁ hp K₁' ν
      let right := src plans₁ hp K₂' ω
      let l := src plans₂ hq gL (EL ν)
      let rSide := src plans₂ hq gR (ER ω)
      let observe (path : master.LiteralPhysicalPath) := let moved := master.literalPhysicalPathEquiv geometry path
        read a moved.1 moved.2.2
      let branch : OriginalRankedGraphPairCell master A O plans₂ := ⟨geometry,l,rSide,selected,columns,active,observe⟩
      let castSide := cast (congrArg (fun k => MBQCOriginalRosterCoherentSide P.n plans₂ (Ref r k Sref) 0) hq)
      let castRef := Equiv.cast (congrArg (fun k => Ref r k Sref) hq)
      let canonical := originalGraphCanonicalRecordedSide source b lam C suffixCap plans₂ (hq ▸ fit)
        marks equatorial H₂ majority rightPauli rightMinor.card t (η₂ ∘ castRef.symm)
      bornWeight η₁ = 1 ∧
      (rspTagReplyAccepted r log₁ ((reply bell a).take (V.msgBound input)) =
        rspTagReplyAccepted r log₂ ((reply bell a).take (V.msgBound input))) ∧
      (∀ path, ProtocolNativeSelectedGraphObserver front prior V prover lam C decode (branch.guardedObserver path)) ∧
      (∀ frame, (branch.arm false frame).Valid front prior V lam C decode marks η₁ left ∧
        (branch.arm true frame).Valid front prior V lam C decode marks η₁ right) ∧
      left.cipher = l.cipher.submatrix id (mbqcOriginalRosterGeometryBasis geometry common 0) ∧
      right.cipher = rSide.cipher.submatrix id (mbqcOriginalRosterGeometryBasis geometry common 0) ∧
      mbqcOriginalRosterGeometryCharacters geometry 0 left.charge = l.charge ∧
      mbqcOriginalRosterGeometryCharacters geometry 0 right.charge = rSide.charge ∧
      (active = true →
        castSide l = canonical L₁ allow₁ (EL ν) ∧ castSide rSide = canonical L₂ allow₂ (ER ω)) := by
  intro r input stop prover bell Sref common marks modes₁ modes₂ hModes₁ hModes₂ hTail master a Labels₁ Labels₂
    K₁ K₂ L₁ L₂ guard₁ guard₂ allow₁ allow₂ ν ω columns selected active witness read log₁ log₂ H₁ H₂ η₁ η₂ pauli
    rightHistory rightMinor rightSmall rightPauli K₁' K₂' L₁' L₂' PKey QKey hObserve hCoefficients
  have hRefObserve (ha : active = true) : protocolNativeGraphOriginalRecordedObserverSupported (Ref := common)
      front prior V prover lam C stop r decode plans₂ columns witness log₂ selected read :=
    originalGraphRecordedObserver_commonWidth hq (hObserve ha)
  have hPair := originalRankedGraphSourcePair_valid (P := prover) (front := front) (prior := prior) (Vfy := V) (decode := decode)
    master geometry hp hq fit marks equatorial H₁ majority pauli raw.minority t η₁ K₁' K₂' L₁' L₂' ν ω
    columns selected active log₂ witness a read hRefObserve
  obtain ⟨gL,gR,EL,ER,hActive,hKey,hPair⟩ := hPair hCoefficients
  refine ⟨gL,gR,EL,ER,hActive,hKey,?_⟩
  intro src left right l rSide observe branch castSide castRef canonical
  have hBell := raw.originalGraphBell_modeBook modes₁ modes₂ hModes₁ hModes₂ majority (V.msgBound input) a
  have hKet : η₁ = η₂ := raw.originalGraphSpectator_modeBook modes₁ modes₂ hModes₁ hModes₂ hTail majority unused
  have hPauli := raw.originalGraphPauli_modeBook modes₂ hModes₂ majority pauliBits rightSmall
    (raw.originalGraphMinority_card.trans_le hSmall)
  have hCount : raw.minority = rightMinor.card := raw.originalGraphMinority_card.symm.trans hPauli.1.symm
  have hWord : pauli = rightPauli := hPauli.2.symm
  have hResponse : H₁ = H₂ := hBell.1
  refine ⟨raw.originalGraphSpectator_mass modes₁ hModes₁ majority unused,hBell.2,hPair.1,hPair.2.1,
    hPair.2.2.1,hPair.2.2.2.1,hPair.2.2.2.2.1,hPair.2.2.2.2.2,?_⟩
  have attach (L : Labels₂ → Source P r Sref) (allow : Labels₂ → Prop) (ν : Labels₂) :
      castSide (src plans₂ hq (fun z => if allow z then L z else 0) ν) = canonical L allow ν := by
    let build (H : Den P) (pauli : RSPTagVertex r → Fin 4) (count : ℕ) (η : common → ℂ) :=
      originalGraphCanonicalRecordedSide source b lam C suffixCap plans₂ (hq ▸ fit) marks equatorial H majority pauli
        count t (η ∘ castRef.symm) L allow ν
    have hRecorded : castSide (src plans₂ hq (fun z => if allow z then L z else 0) ν) = build H₁ pauli raw.minority η₁ :=
      originalGraphSourceCommonSide_recorded_width source b lam C suffixCap plans₂ hq fit marks equatorial H₁ majority
        pauli raw.minority t η₁ L allow ν
    have hChange : build H₁ pauli raw.minority η₁ = build H₂ rightPauli rightMinor.card η₂ := by
      rw [hResponse,hWord,hCount,hKet]
    exact hRecorded.trans hChange
  intro ha
  have hLeft := congrArg (fun F => castSide (src plans₂ hq F (EL ν))) (hActive ha).1
  have hRight := congrArg (fun F => castSide (src plans₂ hq F (ER ω))) (hActive ha).2
  exact ⟨hLeft.trans (attach L₁ allow₁ (EL ν)),hRight.trans (attach L₂ allow₂ (ER ω))⟩

/-- Install the private roster's two literal canonical source arms
at its exact original recorded path. The same observer evaluates the
paired cell and the resulting physical Fourier row. -/
theorem OriginalRankedGraphPairCell.output_canonicalWidth {A O S : Type*}
    [Fintype A] [Fintype S] [DecidableEq S] {r m : ℕ} [NeZero r]
    {P : Prover} {p q : List MBQCCopyPlan} {cap start : ℕ}
    {master : MBQCOriginalRankedGraphRecord P p (Ref r m S) cap start}
    (C : OriginalRankedGraphPairCell master A O q) (ha : C.active = true) (hm : m = mbqcPlanVertices q)
    (L R : ActualSide P r q S)
    (hL : cast (congrArg (fun k => MBQCOriginalRosterCoherentSide P.n q (Ref r k S) 0) hm) C.left = L)
    (hR : cast (congrArg (fun k => MBQCOriginalRosterCoherentSide P.n q (Ref r k S) 0) hm) C.right = R)
    (leftFrame rightFrame : ℕ → Bool) (aux : Matrix (Ref r (mbqcPlanVertices q) S) (Ref r (mbqcPlanVertices q) S) ℂ)
    (path : master.LiteralPhysicalPath) :
    let placed := (MBQCOriginalRankedGraphRecord.ofLiteralPath (P := P) (p := p) (S := Ref r m S) (cap := cap)
      path.1 path.2.2 master.angles master.correction (fun _ => false) path.2.1).transport C.geometry
    let literal := cast (congrArg (fun k => MBQCOriginalRankedGraphRecord P q (Ref r k S) cap start) hm) placed
    let commonAux := cast (congrArg (fun k => Matrix (Ref r k S) (Ref r k S) ℂ) hm.symm) aux
    C.output leftFrame rightFrame commonAux path = literal.selectedPairedOutput C.columns L R
      (MBQCOriginalCopyChoices.ofFunction leftFrame 0 literal.count)
      (MBQCOriginalCopyChoices.ofFunction rightFrame 0 literal.count) C.selected aux (C.observe path) := by
  intro placed literal commonAux
  subst m
  let value (u v : ActualSide P r q S) := literal.selectedPairedOutput C.columns u v
    (MBQCOriginalCopyChoices.ofFunction leftFrame 0 literal.count)
    (MBQCOriginalCopyChoices.ofFunction rightFrame 0 literal.count) C.selected aux (C.observe path)
  have hRow : C.output leftFrame rightFrame commonAux path = value C.left C.right :=
    C.output_ofLiteralPath ha leftFrame rightFrame aux path
  exact hRow.trans (congrArg₂ value hL hR)

end

end QSampVerif.HNTest.NativeMeasurement
