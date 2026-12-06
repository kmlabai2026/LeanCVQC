import Theorems.Lem_QSampVerif_ProtocolNativePristineAxisChart
import Theorems.Lem_QSampVerif_NativeSourcePristineRawSectorOrder

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 13800
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- The original canonical source term has one common raw cell,
copied orientation, and checked tag tuple before sampling the active
first axes, pristine first replies, graph pads, and sweep mask. -/
theorem nativeSourceCanonicalPristineLowReadoutOnSchedule_rawCells
    {S : QFHEScheme} {A Pad Mask Y : Type*} [Fintype A] [Fintype Pad] [Fintype Mask]
    [AddCommMonoid Y] [Module ℝ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (pick : ℕ → Bool) (request : A → (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ x tags, sourceRequestPrepares (request x tags) = pick)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (read : Pad → Mask → NativeSourceCanonicalBranchReader (S := S) P p N Y) :
    let r := p.side
    let windows := rspSourceKeepWindows pick (r*r) N
    ∀ hFull : windows.before.length = r*r,
    let marks := T.map ((rspTagVertexOrder r).trans (finCongr hK.symm)).symm.toEmbedding
    let family (i : Fin windows.before.length) :=
      if h : Fin.cast (hFull.trans hK.symm) i ∈ T then some (f ⟨Fin.cast (hFull.trans hK.symm) i,h⟩) else none
    let hMarked : ∀ i, (family i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks :=
      (nativeSourceLowCanonicalGraphFamily (d := T.card+1) pick hK hFull T (Nat.lt_succ_self _) f).2.1
    let kept := nativeSourceWindowKeptAnchor windows anchor
    let Tags := Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel
    let initial : Tags := fun _ => ((Z,false),(Z,false))
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let e := nativeSourcePristineAttemptEmbedding marks pick N hFull
    let Background (i : Fin windows.before.length) := NativeSourceLowWindowBackgroundRaw P S p.security p.depth i.val
      (first i.val) (next i.val) reference (windows.before.get i).1 (family i)
    let Tail := NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S p.security p.depth
      (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true)) windows.after
    let Other := {j : Fin N // j ∉ Set.range e} → Fin 8 → Axis
    let Unchecked := NativeSourcePristineUncheckedPort r marks → Axis × Bool
    let Comp := NativeSourcePristineSite r marks → Bool
    let aWeight := (Fintype.card A : ℝ)⁻¹
    let pWeight := (Fintype.card Pad : ℝ)⁻¹
    let mWeight := (Fintype.card Mask : ℝ)⁻¹
    let w := ((1 : ℝ)/Fintype.card (Fin 8 → Axis))^N
    let W := nativeSourceFixedOrientationWeight (marks.map (rspTagVertexOrder r).toEmbedding)
    let ok := (Finset.univ : Finset (Fin (r*r) → Bool)).filter
      (fun s => (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t)
    let path (raw : ∀ i, Background i) (outside : Other) (unchecked : Unchecked) (tail : Tail) (x : A) (comp : Comp) :=
      nativeSourcePristineComputationCell P pick reference marks hFull (sourceFirstDecoder p.evalCode)
        kept (request x) family hMarked raw tail outside unchecked initial comp
    let hKeep (raw : ∀ i, Background i) (outside : Other) (unchecked : Unchecked) (tail : Tail) (x : A) (comp : Comp) :
        r*r ≤ ((path raw outside unchecked tail x comp).log (r*r)).retained.length := by
      let v := path raw outside unchecked tail x comp
      have hPrep : sourceRequestPrepares v.request = pick := hRequest x _
      have hSchedule : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares v.request) (r*r) N := by
        rw [hPrep]
        exact (rspSourceKeepWindows_spec pick (r*r) N).1
      exact ((v.retained_length (r*r) N (rspSourceKeepWindows_spec pick (r*r) N).2 hSchedule).trans hFull).ge
    let average : NativeSourceCanonicalBranchReader (S := S) P p N Y :=
      fun pick vertices full modes marked path keep s tags log density =>
        pWeight • ∑ pad : Pad, mWeight • ∑ mask : Mask,
          read pad mask pick vertices full modes marked path keep s tags log density
    aWeight • ∑ x : A, nativeSourceCanonicalPristineLowReadoutOnSchedule P p N hK pick (request x) (hRequest x)
      reference anchor t T f average =
    w • ∑ raw : ∀ i, Background i, ∑ outside : Other, ∑ unchecked : Unchecked, ∑ tail : Tail,
      ∑ s ∈ ok, W • ∑ tags : Tags, aWeight • ∑ x : A, ∑ comp : Comp,
        let v := path raw outside unchecked tail x comp
        let keep := hKeep raw outside unchecked tail x comp
        let log := (v.log (r*r)).withCheckedTags r marks tags
        let density := NativeSourceLowFixedPath.canonicalOrientationDensity v hFull keep marks s tags
        pWeight • ∑ pad : Pad, mWeight • ∑ mask : Mask,
          read pad mask pick marks hFull family hMarked v keep s tags log density := by
  intro r windows hFull marks family hMarked kept Tags initial first next e Background Tail Other Unchecked Comp
    aWeight pWeight mWeight w W ok path hKeep average
  have hAxes := nativeSourceCanonicalPristineLowReadoutOnSchedule_axisAndComputationLast P p N hK pick request hRequest
    reference anchor t T f average hFull
  refine hAxes.trans ?_
  apply congrArg (w • ·)
  refine Finset.sum_congr rfl fun raw _ => Finset.sum_congr rfl fun outside _ =>
    Finset.sum_congr rfl fun unchecked _ => Finset.sum_congr rfl fun tail _ => ?_
  let cell := path raw outside unchecked tail
  let keep := hKeep raw outside unchecked tail
  let readCell (x : A) (comp : Comp) := average pick marks hFull family hMarked (cell x comp) (keep x comp)
  exact nativeSourcePristineRawSector_order hFull cell keep marks t aWeight readCell

end QSampVerif.HNTest.NativeMeasurement
