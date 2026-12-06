import Theorems.Lem_QSampVerif_ProtocolNativePristineRankedProfileCentered
import Theorems.Lem_QSampVerif_ProtocolNativePristinePhysicalFrameBudget
import Theorems.Lem_QSampVerif_ProtocolNativeGraphProfileFrameArity

set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 14800
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical

attribute [local irreducible] protocolPreparationPublicSetup protocolPreparationGeometry protocolScale
  protocolPreparationFrontSetup protocolRosterPlansFromTape commonInput TargetCircuit.encode

private abbrev K (lam : ℕ) (C : TargetCircuit) :=
  (protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side
private abbrev M (lam : ℕ) (C : TargetCircuit) := mbqcVertexCount (protocolPreparationGeometry lam C)
private abbrev cutoff (lam : ℕ) (C : TargetCircuit) := 256*(8*protocolScale lam C.encode.length)
private abbrev Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)

/-- The supported physical Fourier frames of one original mode profile. -/
abbrev originalGraphProfileFrames {k : ℕ} (plans : List MBQCCopyPlan) (fit : mbqcPlanVertices plans ≤ k)
    (T : Finset (Fin k)) (i : Fin T.card → Bool) :=
  let E := mbqcOriginalGraphMarkedEmbedding plans
    (originalGraphSourceEquator plans fit T (originalGraphProfileEquatorial T i))
  MBQCOriginalFourierChoice (fun j : Fin (mbqcPlanEdgeRounds plans) =>
    decide (j.val ∈ mbqcOriginalMarkedFrameClocks E))

/-- The actual paired graph rows and their positive source references
on the two original marked sign sectors. -/
def ProtocolNativePristineRankedPhysicalProfileBounds {S : QFHEScheme} {b : ℕ}
    (front prior V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (target : Qubits width → ℝ) (error : ℝ) : Prop :=
    let x := commonInput lam C
    let boundary := (offset x).length
    let suffixCap := (suffix x).length
    let source := family lam C
    let tape := protocolNativePristineRankedProfileTape source b lam C suffixCap boundary T
    let plans (i : Fin T.card → Bool) := protocolRosterPlansFromTape lam C boundary (tape i)
    let p (i : Fin T.card → Bool) := protocolPreparationFrontSetup source b lam C suffixCap (plans i)
    let valid (i : Fin T.card → Bool) := protocolPreparationFrontSetup_valid source b lam C suffixCap (plans i)
    let fit (i : Fin T.card → Bool) :=
      (protocolPreparationPublicSetup_sameSizes source b lam C suffixCap (plans i)
        (protocolRosterPlansFromTape_geometry lam C boundary (tape i))).1
    let hK (i : Fin T.card → Bool) : K lam C = (p i).side*(p i).side := congrArg (fun n : ℕ => n*n) (fit i)
    let _ : ∀ i : Fin T.card → Bool, NeZero (p i).side := fun i => ⟨(valid i).2.2.2.1.ne'⟩
    let hSize (i : Fin T.card → Bool) : M lam C ≤ (p i).side*(p i).side := hK i ▸ protocolPreparationPublic_fits lam C
    let N (i : Fin T.card → Bool) := rspAttemptCount (p i).calibration (K lam C) (p i).defect
    let hModes (i : Fin T.card → Bool) := (valid i).2.2.2.2.trans (hK i).symm
    let hGeo (i : Fin T.card → Bool) := protocolRosterPlansFromTape_geometry lam C boundary (tape i)
    let hPlaced (i : Fin T.card → Bool) : mbqcPlanVertices (plans i) ≤ K lam C :=
      (congrArg mbqcVertexCount (hGeo i)).le.trans (protocolPreparationPublic_fits lam C)
    let eq (i : Fin T.card → Bool) := originalGraphSourceEquator (plans i) (hPlaced i) T (originalGraphProfileEquatorial T i)
    let co (i : Fin T.card → Bool) := originalGraphSourceComp (plans i) (hPlaced i) T (originalGraphProfileEquatorial T i)
    let F (i : Fin T.card → Bool) := originalGraphProfileFrames (plans i) (hPlaced i) T i
    let L (i : Fin T.card → Bool) := F i × Labels (eq i).card (co i).card
    let read (Y : Type) (i : Fin T.card → Bool) :=
      NativeSourcePristineGraphRawReader (S := S) (Y := Y) P (p i) (N i) (K lam C) (M lam C) (hK i) (hSize i)
        (fun _ => default) reference T f
    let ref (i : Fin T.card → Bool) (right : Bool) :=
      nativeSourcePristineGraphReferenceReader (S := S) P (p i) (N i) (K lam C) (M lam C) (hK i) (hSize i) (hModes i)
        (fun _ => default) reference (fun _ => 0) T f right
    let literal (neg : Bool) (i : Fin T.card → Bool) :=
      protocolNativePristineRankedProfileRawReader (S := S) front prior V source b lam C P suffixCap boundary
        (p i) (hK i) (hSize i) reference width T f majority q word neg i
    ∀ (out : Bool → (i : Fin T.card → Bool) → L i → L i → read (Qubits width → ℂ) i)
      (left right : Bool → (i : Fin T.card → Bool) → L i → read ℝ i),
    (∀ (arm : Bool) i setup,
      let marked := nativeSourceCastFamily (hModes i).symm T f
      nativeSourceCanonicalPristineMixedReferenceMass (S := S) P (p i) (N i) ((hModes i).trans (hK i))
        setup (fun _ => default) reference (fun _ => 0) marked.1 marked.2 arm ≤ 1) →
    (∀ neg i bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder (p i).side).trans (finCongr (hK i).symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < cutoff lam C →
      literal neg i bg full outside raw outTags unchecked tail s tags =
        ∑ a : L i, ∑ c : L i, out neg i a c bg full outside raw outTags unchecked tail s tags) →
    (∀ i (frame : F i) bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder (p i).side).trans (finCongr (hK i).symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < cutoff lam C →
      (∑ ν : Labels (eq i).card (co i).card, ∑ neg : Bool, left neg i (frame,ν) bg full outside raw outTags unchecked tail s tags) ≤
        (2 : ℝ)^T.card * ref i false bg full outside raw outTags unchecked tail s tags) →
    (∀ i (frame : F i) bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder (p i).side).trans (finCongr (hK i).symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < cutoff lam C →
      (∑ ν : Labels (eq i).card (co i).card, ∑ neg : Bool, right neg i (frame,ν) bg full outside raw outTags unchecked tail s tags) ≤
        (2 : ℝ)^T.card * ref i true bg full outside raw outTags unchecked tail s tags) →
    (∀ neg i a bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder (p i).side).trans (finCongr (hK i).symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < cutoff lam C →
      0 ≤ left neg i a bg full outside raw outTags unchecked tail s tags) →
    (∀ neg i c bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder (p i).side).trans (finCongr (hK i).symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < cutoff lam C →
      0 ≤ right neg i c bg full outside raw outTags unchecked tail s tags) →
    (∀ neg i a c bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder (p i).side).trans (finCongr (hK i).symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < cutoff lam C →
      acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (out neg i a c bg full outside raw outTags unchecked tail s tags)) ≤
        error * Real.sqrt (left neg i a bg full outside raw outTags unchecked tail s tags *
          right neg i c bg full outside raw outTags unchecked tail s tags)) →
    ProtocolNativePristineRankedLocalProfileEstimate S b front prior V suffix offset family lam C P reference width
      T f majority q word target error

/-- The two actual local graph/forest estimates on the same guarded
profile reader give the signed output estimate for the original
marked sector. The diagonal budgets and cross-arm bound are taken
before the original raw source average. -/
theorem protocolNativePristineRankedLocalProfileEstimate_of_graphRaw {S : QFHEScheme} {b : ℕ}
    (front prior V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (target : Qubits width → ℝ) (error : ℝ)
    (hError : 0 ≤ error) :
    ProtocolNativePristineRankedPhysicalProfileBounds (S := S) (b := b) front prior V suffix offset family
      lam C P reference width T f majority q word target error := by
  unfold ProtocolNativePristineRankedPhysicalProfileBounds

  intro x boundary suffixCap source tape plans p valid fit hK inst hSize N hModes hGeo hPlaced eq co F L read ref literal
    out left right hNorm hPair hL hR hPosL hPosR hCross
  let _ : ∀ i : Fin T.card → Bool, NeZero (p i).side := inst
  let fi (i : Fin T.card → Bool) : Fintype (F i) := inferInstance
  let _ : ∀ i, Fintype (F i) := fi
  let active := originalGraphActiveModeProfile (M lam C) T
  have hArity (i : Fin T.card → Bool) :
      (eq i).card = nativePhysicalProfileEquatorialCount active i ∧
        (co i).card = nativePhysicalProfileComputationalCount active i := by
    have h := originalGraphSourceProfileArities (plans i) (hPlaced i) T i
    have hCount : mbqcPlanVertices (plans i) = M lam C := congrArg mbqcVertexCount (hGeo i)
    simpa only [active,hCount] using h
  have hFrame (i : Fin T.card → Bool) : Fintype.card (F i) ≤ 2^(eq i).card :=
    mbqcOriginalMarkedFrameChoices_card_le (mbqcOriginalGraphMarkedEmbedding (plans i) (eq i))
  let e (i : Fin T.card → Bool) := (eq i).card
  let z (i : Fin T.card → Bool) := (co i).card
  let cipher (i : Fin T.card → Bool) (_ : Fin (N i)) : RSPAttemptCipherCoins S (p i).security (p i).depth := default
  let anchor (i : Fin T.card → Bool) (_ : Fin (N i)) : Fin 9 := 0
  have hGeneral := @protocolNativePristineGraphRaw_centered_markedProfiles S (Qubits width) inferInstance
    P (K lam C) (M lam C) T f active e z e z F F fi fi
    (fun i => (hArity i).1.le) (fun i => (hArity i).2.le)
    (fun i => (hArity i).1.le) (fun i => (hArity i).2.le) hFrame hFrame
    p inst hK hModes hSize reference (cutoff lam C : ℝ) (fun o => (target o : ℂ)) error hError
  have hRead := hGeneral cipher anchor out left right
  have hNormalized := hRead hNorm
  have hLeftReference := hNormalized hL
  have hRightReference := hLeftReference hR
  have hLeftPositive := hRightReference hPosL
  have hRightPositive := hLeftPositive hPosR
  have hCentered := hRightPositive hCross
  obtain ⟨weight,hWeight,hFold⟩ := hCentered
  refine ⟨weight,hWeight,?_⟩
  intro neg
  have hCell (i : Fin T.card → Bool) :
      protocolNativePristineRankedProfileReadout S b front prior V suffix offset family lam C P reference width
        T f majority q word neg i =
      ∑ a : L i, ∑ c : L i,
        nativeSourcePristineGraphRawFold P (p i) (N i) (K lam C) (M lam C) (hK i) (hSize i) (fun _ => default)
          reference (cutoff lam C : ℝ) T f (out neg i a c) :=
    nativeSourcePristineGraphRawFold_pairSum P (p i) (N i) (K lam C) (M lam C) (hK i) (hSize i)
      (fun _ => default) reference (cutoff lam C : ℝ) T f (literal neg i) (out neg i) (hPair neg i)
  simpa only [hCell] using hFold neg

end QSampVerif.HNTest.NativeMeasurement
