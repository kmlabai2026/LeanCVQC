import Theorems.Lem_QSampVerif_ProtocolNativePristineSharedRawBound
import Theorems.Lem_QSampVerif_ProtocolNativePristineSourceReferenceBound
import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourcePhysicalReference

set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 15300

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel Distillation
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

private abbrev Density (n j : ℕ) := Matrix (Qubits (nativeSourceWidth n j)) (Qubits (nativeSourceWidth n j)) ℂ

/-- One arm of the original source, read before Bell on the exact full
retained path. Its raw coefficient uses the physical source record and
its score is the original source score. -/
noncomputable def nativeSourceOriginalGraphAxisReference
    {S : QFHEScheme} {κ L r : ℕ} [NeZero r] {P : Prover} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (path : NativeSourceLowFixedPath P S κ L windows family)
    (hFull : windows.before.length = r*r) (hKeep : r*r ≤ (path.log (r*r)).retained.length)
    (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (copied : Fin (r*r) → Bool) (calibration defect : ℕ) (right : Bool) : ℝ :=
  let input := amplitudeDensity (zeroState P.n)
  let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
  let X := {path.orientationHistory hFull hKeep input hInput right with copied := copied}
  let tail := cast (congrArg (Density P.n) hFull) path.trailing.2
  if rspAttemptChecks calibration defect (r*r) ((path.log (r*r)).withCheckedTags r marks tags) then
    ∑ j, refMass (liveReference (RSPTagVertex r → Bool) (X.computationReferenceAux marks tags))
      (X.computationReferenceOperator marks tail j)
  else 0

theorem nativeSourceOriginalGraphAxisReference_nonneg
    {S : QFHEScheme} {κ L r : ℕ} [NeZero r] {P : Prover} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (path : NativeSourceLowFixedPath P S κ L windows family)
    (hFull : windows.before.length = r*r) (hKeep : r*r ≤ (path.log (r*r)).retained.length)
    (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (copied : Fin (r*r) → Bool) (calibration defect : ℕ) (right : Bool) :
    0 ≤ nativeSourceOriginalGraphAxisReference path hFull hKeep marks tags copied calibration defect right := by
  let input := amplitudeDensity (zeroState P.n)
  let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
  let X := {path.orientationHistory hFull hKeep input hInput right with copied := copied}
  let tail : Density P.n (r*r) := cast (congrArg (Density P.n) hFull) path.trailing.2
  let Ω := liveReference (RSPTagVertex r → Bool) (X.computationReferenceAux marks tags)
  have hΩ : Ω.PosSemidef := liveReference_pos _ (X.graphSpectatorWorkspace_pos marks tags (zeroState P.n) rfl)
  by_cases hScore : rspAttemptChecks calibration defect (r*r) ((path.log (r*r)).withCheckedTags r marks tags) = true
  · let K := X.computationReferenceOperator marks tail
    have hValue : nativeSourceOriginalGraphAxisReference path hFull hKeep marks tags copied calibration defect right =
        ∑ j, refMass Ω (K j) := by
      simp only [nativeSourceOriginalGraphAxisReference,if_pos hScore]
      rfl
    rw [hValue]
    exact Finset.sum_nonneg fun j _ => (RCLike.nonneg_iff.mp ((hΩ.mul_mul_conjTranspose_same (K j)).trace_nonneg)).1
  · unfold nativeSourceOriginalGraphAxisReference
    rw [if_neg hScore]

/-- The reference of a full raw cell uses the original uniform source
axes and the exact multiplicity of pristine first replies. -/
noncomputable def nativeSourcePristineRawReferenceCell
    {S : QFHEScheme} {A : Type*} [Fintype A]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K : ℕ) (hK : K = p.side*p.side)
    (pick : ℕ → Bool) (request : A → (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ x tags, sourceRequestPrepares (request x tags) = pick)
    (reference : Question 9) (anchor : Fin N → Fin 9) (T : Finset (Fin K))
    (f : ↥T → SourceDefectFamily) (right : Bool)
    (hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side)
    : NativeSourcePristineRawCellReader (S := S) (Y := ℝ) P p N K hK pick reference T f hFull :=
    let r := p.side
    let windows := rspSourceKeepWindows pick (r*r) N
    let marks := T.map ((rspTagVertexOrder r).trans (finCongr hK.symm)).symm.toEmbedding
    let family (i : Fin windows.before.length) :=
      if h : Fin.cast (hFull.trans hK.symm) i ∈ T then some (f ⟨Fin.cast (hFull.trans hK.symm) i,h⟩) else none
    let hMarked : ∀ i, (family i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks :=
      (nativeSourceLowCanonicalGraphFamily (d := T.card+1) pick hK hFull T (Nat.lt_succ_self _) f).2.1
    let Tags := Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let e := nativeSourcePristineAttemptEmbedding marks pick N hFull
    let Background (i : Fin windows.before.length) := NativeSourceLowWindowBackgroundRaw P S p.security p.depth i.val
      (first i.val) (next i.val) reference (windows.before.get i).1 (family i)
    let Tail := NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S p.security p.depth
      (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true)) windows.after
    let Other := {j : Fin N // j ∉ Set.range e} → Fin 8 → Axis
    let Unchecked := NativeSourcePristineUncheckedPort r marks → Axis × Bool
    let kept := nativeSourceWindowKeptAnchor windows anchor
    let initial : Tags := fun _ => ((Z,false),(Z,false))
    let Comp := NativeSourcePristineSite r marks → Bool
    let aWeight := (Fintype.card A : ℝ)⁻¹
    let path (raw : ∀ i, Background i) (outside : Other) (unchecked : Unchecked) (tail : Tail) (x : A) :=
      nativeSourcePristineComputationCell P pick reference marks hFull (sourceFirstDecoder p.evalCode)
        kept (request x) family hMarked raw tail outside unchecked initial (fun _ => false)
    let hKeep (raw : ∀ i, Background i) (outside : Other) (unchecked : Unchecked) (tail : Tail) (x : A) :
        r*r ≤ ((path raw outside unchecked tail x).log (r*r)).retained.length := by
      let v := path raw outside unchecked tail x
      have hPrep : sourceRequestPrepares v.request = pick := hRequest x _
      have hSchedule : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares v.request) (r*r) N := by
        rw [hPrep]
        exact (rspSourceKeepWindows_spec pick (r*r) N).1
      exact ((v.retained_length (r*r) N (rspSourceKeepWindows_spec pick (r*r) N).2 hSchedule).trans hFull).ge
    fun raw outside unchecked tail s tags =>
      (Fintype.card Comp : ℝ) * (aWeight * ∑ x : A,
        nativeSourceOriginalGraphAxisReference (path raw outside unchecked tail x) hFull
          (hKeep raw outside unchecked tail x) marks tags s p.calibration p.defect right)

private theorem rawPositiveFold_reference_le {A Raw Other Unchecked Tail Orient Tags : Type*}
    [Fintype A] [Fintype Raw] [Fintype Other] [Fintype Unchecked] [Fintype Tail] [Fintype Orient] [Fintype Tags]
    (ok : Finset Orient) (w W c a : ℝ) (hw : 0 ≤ w) (hW : 0 ≤ W) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (v : A → Raw → Other → Unchecked → Tail → Orient → Tags → ℝ)
    (hv : ∀ x raw outside unchecked tail s tags, 0 ≤ v x raw outside unchecked tail s tags) :
    w * (∑ raw, ∑ outside, ∑ unchecked, ∑ tail, ∑ s ∈ ok, W * ∑ tags, c * (a * ∑ x, v x raw outside unchecked tail s tags)) ≤
      a * ∑ x, w*c * ∑ raw, ∑ outside, ∑ unchecked, ∑ tail, ∑ tags, ∑ s, W * v x raw outside unchecked tail s tags := by
  let full := w * (∑ raw, ∑ outside, ∑ unchecked, ∑ tail, ∑ s, W * ∑ tags,
    c * (a * ∑ x, v x raw outside unchecked tail s tags))
  have hLe : w * (∑ raw, ∑ outside, ∑ unchecked, ∑ tail, ∑ s ∈ ok, W * ∑ tags,
      c * (a * ∑ x, v x raw outside unchecked tail s tags)) ≤ full := by
    apply mul_le_mul_of_nonneg_left _ hw
    refine Finset.sum_le_sum fun raw _ => Finset.sum_le_sum fun outside _ => Finset.sum_le_sum fun unchecked _ =>
      Finset.sum_le_sum fun tail _ => ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun s _ _ =>
      mul_nonneg hW (Finset.sum_nonneg fun tags _ =>
        mul_nonneg hc (mul_nonneg ha (Finset.sum_nonneg fun x _ => hv x raw outside unchecked tail s tags))))
  refine hLe.trans_eq ?_
  unfold full
  simp only [Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset Raw)),
    Finset.sum_comm (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset Other)),
    Finset.sum_comm (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset Unchecked)),
    Finset.sum_comm (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset Tail)),
    Finset.sum_comm (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset Tags)),
    Finset.sum_comm (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset Orient)),
    Finset.sum_comm (s := (Finset.univ : Finset Tags)) (t := (Finset.univ : Finset Orient))]
  refine Finset.sum_congr rfl fun raw _ => Finset.sum_congr rfl fun outside _ =>
    Finset.sum_congr rfl fun unchecked _ => Finset.sum_congr rfl fun tail _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun tags _ => Finset.sum_congr rfl fun x _ => ?_
  ring

/-- The existing normalized mixed source reference on a named full
retained schedule and its actual original first-axis tape. -/
noncomputable def nativeSourcePristineMixedReferenceOnSchedule
    {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K : ℕ) (hK : K = p.side*p.side)
    (pick : ℕ → Bool) (request : (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ tags, sourceRequestPrepares (request tags) = pick)
    (reference : Question 9) (anchor : Fin N → Fin 9) (T : Finset (Fin K))
    (f : ↥T → SourceDefectFamily) (right : Bool)
    (hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side) : ℝ :=
    let r := p.side
    let windows := rspSourceKeepWindows pick (r*r) N
    let marks := T.map ((rspTagVertexOrder r).trans (finCongr hK.symm)).symm.toEmbedding
    let family (i : Fin windows.before.length) :=
      if h : Fin.cast (hFull.trans hK.symm) i ∈ T then some (f ⟨Fin.cast (hFull.trans hK.symm) i,h⟩) else none
    let hMarked : ∀ i, (family i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks :=
      (nativeSourceLowCanonicalGraphFamily (d := T.card+1) pick hK hFull T (Nat.lt_succ_self _) f).2.1
    let initial : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel := fun _ => ((Z,false),(Z,false))
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    nativeSourcePristineMixedReferenceFold P S p.security p.depth pick reference marks hFull
      (sourceFirstDecoder p.evalCode) (nativeSourceWindowKeptAnchor windows anchor) request hRequest
      input hInput p.calibration p.defect right family hMarked initial

/-- Sweeping all original copied orientations removes the cutoff and
gives the original mixed positive reference averaged over the same
first-axis words. Every weight and the pristine-reply multiplicity
comes from the original source experiment. -/
theorem nativeSourcePristineRawCellFold_reference_le
    {S : QFHEScheme} {A : Type*} [Fintype A]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K : ℕ) (hK : K = p.side*p.side)
    (pick : ℕ → Bool) (request : A → (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ x tags, sourceRequestPrepares (request x tags) = pick)
    (reference : Question 9) (anchor : Fin N → Fin 9) (T : Finset (Fin K))
    (f : ↥T → SourceDefectFamily) (right : Bool)
    (hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side)
    (t : ℝ) :
    nativeSourcePristineRawCellFold (S := S) P p N K hK pick reference T f hFull t
      (nativeSourcePristineRawReferenceCell (S := S) P p N K hK pick request hRequest reference anchor T f right hFull) ≤
    (Fintype.card A : ℝ)⁻¹ * ∑ a : A, nativeSourcePristineMixedReferenceOnSchedule (S := S) P p N K hK
      pick (request a) (hRequest a) reference anchor T f right hFull := by
  let r := p.side
  let windows := rspSourceKeepWindows pick (r*r) N
  let marks := T.map ((rspTagVertexOrder r).trans (finCongr hK.symm)).symm.toEmbedding
  let family (i : Fin windows.before.length) :=
    if h : Fin.cast (hFull.trans hK.symm) i ∈ T then some (f ⟨Fin.cast (hFull.trans hK.symm) i,h⟩) else none
  let hMarked : ∀ i, (family i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks :=
    (nativeSourceLowCanonicalGraphFamily (d := T.card+1) pick hK hFull T (Nat.lt_succ_self _) f).2.1
  let Tags := Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel
  let first := nativeOriginalRetainedStep P windows false
  let next := nativeOriginalRetainedStep P windows true
  let e := nativeSourcePristineAttemptEmbedding marks pick N hFull
  let Background (i : Fin windows.before.length) := NativeSourceLowWindowBackgroundRaw P S p.security p.depth i.val
    (first i.val) (next i.val) reference (windows.before.get i).1 (family i)
  let Tail := NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S p.security p.depth
    (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true)) windows.after
  let Other := {j : Fin N // j ∉ Set.range e} → Fin 8 → Axis
  let Unchecked := NativeSourcePristineUncheckedPort r marks → Axis × Bool
  let kept := nativeSourceWindowKeptAnchor windows anchor
  let initial : Tags := fun _ => ((Z,false),(Z,false))
  let Comp := NativeSourcePristineSite r marks → Bool
  let aWeight := (Fintype.card A : ℝ)⁻¹
  let path (raw : ∀ i, Background i) (outside : Other) (unchecked : Unchecked) (tail : Tail) (x : A) :=
    nativeSourcePristineComputationCell P pick reference marks hFull (sourceFirstDecoder p.evalCode)
      kept (request x) family hMarked raw tail outside unchecked initial (fun _ => false)
  let hKeep (raw : ∀ i, Background i) (outside : Other) (unchecked : Unchecked) (tail : Tail) (x : A) :
      r*r ≤ ((path raw outside unchecked tail x).log (r*r)).retained.length := by
    let v := path raw outside unchecked tail x
    have hPrep : sourceRequestPrepares v.request = pick := hRequest x _
    have hSchedule : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares v.request) (r*r) N := by
      rw [hPrep]
      exact (rspSourceKeepWindows_spec pick (r*r) N).1
    exact ((v.retained_length (r*r) N (rspSourceKeepWindows_spec pick (r*r) N).2 hSchedule).trans hFull).ge
  let C := Fintype.card Comp
  let w := ((1 : ℝ)/Fintype.card (Fin 8 → Axis))^N
  let W := nativeSourceFixedOrientationWeight (marks.map (rspTagVertexOrder r).toEmbedding)
  let Orient := Fin (r*r) → Bool
  let ok := (Finset.univ : Finset Orient).filter
    (fun s => (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t)
  let v (x : A) (raw : ∀ i, Background i) (outside : Other) (unchecked : Unchecked) (tail : Tail)
      (s : Orient) (tags : Tags) :=
    nativeSourceOriginalGraphAxisReference (path raw outside unchecked tail x) hFull
      (hKeep raw outside unchecked tail x) marks tags s p.calibration p.defect right
  have hV (x : A) (raw : ∀ i, Background i) (outside : Other) (unchecked : Unchecked) (tail : Tail)
      (s : Orient) (tags : Tags) : 0 ≤ v x raw outside unchecked tail s tags :=
    nativeSourceOriginalGraphAxisReference_nonneg _ hFull _ marks tags s p.calibration p.defect right
  have hW : 0 ≤ W := by unfold W nativeSourceFixedOrientationWeight; positivity
  have hMix (x : A) :
      nativeSourcePristineMixedReferenceOnSchedule (S := S) P p N K hK
        pick (request x) (hRequest x) reference anchor T f right hFull =
        w*C * ∑ raw, ∑ outside, ∑ unchecked, ∑ tail, ∑ tags, ∑ s, W * v x raw outside unchecked tail s tags := by
    unfold nativeSourcePristineMixedReferenceOnSchedule nativeSourcePristineMixedReferenceFold
    dsimp only
    apply congrArg ((w*(C : ℝ)) * ·)
    refine Finset.sum_congr rfl fun raw _ => Finset.sum_congr rfl fun outside _ =>
      Finset.sum_congr rfl fun unchecked _ => Finset.sum_congr rfl fun tail _ => ?_
    unfold nativeSourceScoredMixedComputationReferenceMass
    refine Finset.sum_congr rfl fun tags _ => Finset.sum_congr rfl fun s _ => ?_
    change W * _ = W * _
    apply congrArg (W * ·)
    unfold v nativeSourceOriginalGraphAxisReference
    rfl
  rw [show (Fintype.card A : ℝ)⁻¹ * (∑ x : A, nativeSourcePristineMixedReferenceOnSchedule (S := S) P p N K hK
    pick (request x) (hRequest x) reference anchor T f right hFull) =
      aWeight * ∑ x, w*C * ∑ raw, ∑ outside, ∑ unchecked, ∑ tail, ∑ tags, ∑ s, W * v x raw outside unchecked tail s tags by
        simp only [hMix,aWeight]]
  exact rawPositiveFold_reference_le ok w W C aWeight (by positivity) hW (by positivity) (by positivity) v hV

end QSampVerif.HNTest.NativeMeasurement
