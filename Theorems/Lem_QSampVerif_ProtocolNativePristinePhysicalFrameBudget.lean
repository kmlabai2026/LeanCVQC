import Theorems.Lem_QSampVerif_ProtocolNativePristineChargedFrameReference
import Theorems.Lem_QSampVerif_ProtocolOriginalMarkedModeProfile

set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 15300
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeLabel NativeLabel.MarkedSourcePrepass
open scoped Classical

private abbrev Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev Profile (j : ℕ) := Fin j → Bool

private theorem rawReference_nonneg {S : QFHEScheme} (P : Prover) (p : RSPPublicSetup) [NeZero p.side]
    (N K m : ℕ) (hK : K = p.side*p.side) (hSize : m ≤ p.side*p.side)
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (t : ℝ) (T : Finset (Fin K)) (family : ↥T → SourceDefectFamily)
    (mass : NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T family)
    (hMass : ∀ bg full outside raw outTags unchecked tail copied tags,
      let marks := T.map ((rspTagVertexOrder p.side).trans (finCongr hK.symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks copied) : ℝ) < t →
      0 ≤ mass bg full outside raw outTags unchecked tail copied tags) :
    0 ≤ nativeSourcePristineGraphRawReference P p N K m hK hSize cipher reference t T family mass := by
  have h := nativeSourcePristineGraphRawFold_cauchy P p N K m hK hSize cipher reference t T family mass mass
    (fun _ _ _ _ _ _ _ _ _ => 0) (fun bg full outside raw outTags unchecked tail copied tags hs => by
      have hp := hMass bg full outside raw outTags unchecked tail copied tags hs
      exact ⟨hp,hp,Real.sqrt_nonneg _⟩)
  exact h.1

/-- Apply the supported-frame estimate after accumulating the actual
original raw source cells. The local centered estimates can use the
whole original rank mean in each cell, and both original sign sectors
share each fixed frame's normalized source budget. -/
theorem protocolNativePristineGraphRaw_centered_markedProfiles {S : QFHEScheme} {O : Type*} [Fintype O]
    (P : Prover) {K m : ℕ} (T : Finset (Fin K)) (family : ↥T → SourceDefectFamily)
    (active : Finset (Fin T.card)) (e z e' z' : Profile T.card → ℕ)
    (F G : Profile T.card → Type*) [∀ i, Fintype (F i)] [∀ i, Fintype (G i)]
    (hE : ∀ i, e i ≤ nativePhysicalProfileEquatorialCount active i)
    (hZ : ∀ i, z i ≤ nativePhysicalProfileComputationalCount active i)
    (hE' : ∀ i, e' i ≤ nativePhysicalProfileEquatorialCount active i)
    (hZ' : ∀ i, z' i ≤ nativePhysicalProfileComputationalCount active i)
    (hF : ∀ i, Fintype.card (F i) ≤ 2^(e i)) (hG : ∀ i, Fintype.card (G i) ≤ 2^(e' i))
    (p : Profile T.card → RSPPublicSetup) [∀ i, NeZero (p i).side]
    (hK : ∀ i, K = (p i).side*(p i).side) (hModes : ∀ i, (p i).modes.length = K)
    (hSize : ∀ i, m ≤ (p i).side*(p i).side)
    (reference : Question 9) (t : ℝ) (target : O → ℂ) (error : ℝ) (hError : 0 ≤ error) :
    let N (i : Profile T.card) := rspAttemptCount (p i).calibration K (p i).defect
    ∀ (cipher : ∀ i, Fin (N i) → RSPAttemptCipherCoins S (p i).security (p i).depth)
      (anchor : ∀ i, Fin (N i) → Fin 9),
    let readOutput (i : Profile T.card) :=
      NativeSourcePristineGraphRawReader (S := S) (Y := O → ℂ) P (p i) (N i) K m (hK i) (hSize i) (cipher i) reference T family
    let readMass (i : Profile T.card) :=
      NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P (p i) (N i) K m (hK i) (hSize i) (cipher i) reference T family
    let L (i : Profile T.card) := F i × Labels (e i) (z i)
    let R (i : Profile T.card) := G i × Labels (e' i) (z' i)
    let ref (i : Profile T.card) (right : Bool) :=
      nativeSourcePristineGraphReferenceReader P (p i) (N i) K m (hK i) (hSize i) (hModes i)
        (cipher i) reference (anchor i) T family right
    ∀ (output : Bool → (i : Profile T.card) → L i → R i → readOutput i)
      (left : Bool → (i : Profile T.card) → L i → readMass i)
      (right : Bool → (i : Profile T.card) → R i → readMass i),
    (∀ (arm : Bool) i setup,
      let marked := nativeSourceCastFamily (hModes i).symm T family
      nativeSourceCanonicalPristineMixedReferenceMass P (p i) (N i) ((hModes i).trans (hK i))
        setup (cipher i) reference (anchor i) marked.1 marked.2 arm ≤ 1) →
    (∀ i (f : F i) bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder (p i).side).trans (finCongr (hK i).symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t →
      (∑ ν : Labels (e i) (z i), ∑ neg : Bool, left neg i (f,ν) bg full outside raw outTags unchecked tail s tags) ≤
        (2 : ℝ)^T.card * ref i false bg full outside raw outTags unchecked tail s tags) →
    (∀ i (g : G i) bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder (p i).side).trans (finCongr (hK i).symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t →
      (∑ ω : Labels (e' i) (z' i), ∑ neg : Bool, right neg i (g,ω) bg full outside raw outTags unchecked tail s tags) ≤
        (2 : ℝ)^T.card * ref i true bg full outside raw outTags unchecked tail s tags) →
    (∀ neg i a bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder (p i).side).trans (finCongr (hK i).symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t →
      0 ≤ left neg i a bg full outside raw outTags unchecked tail s tags) →
    (∀ neg i b bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder (p i).side).trans (finCongr (hK i).symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t →
      0 ≤ right neg i b bg full outside raw outTags unchecked tail s tags) →
    (∀ neg i a b bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder (p i).side).trans (finCongr (hK i).symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t →
      acceptedL1 (centerAccepted target (output neg i a b bg full outside raw outTags unchecked tail s tags)) ≤ error *
        Real.sqrt (left neg i a bg full outside raw outTags unchecked tail s tags *
          right neg i b bg full outside raw outTags unchecked tail s tags)) →
    let fold (i : Profile T.card) (val : readOutput i) :=
      nativeSourcePristineGraphRawFold P (p i) (N i) K m (hK i) (hSize i) (cipher i) reference t T family val
    ∃ weight : Bool → ℝ, (∑ s : Bool, weight s) ≤ (68 : ℝ)^T.card ∧
      ∀ neg, acceptedL1 (centerAccepted target (∑ i : Profile T.card, ∑ a : L i, ∑ b : R i,
        fold i (output neg i a b))) ≤ error * weight neg := by
  intro N cipher anchor readOutput readMass L R ref output left right hNormalized hLeft hRight hPosL hPosR hCross fold
  let measure (i : Profile T.card) (mass : readMass i) :=
    nativeSourcePristineGraphRawReference P (p i) (N i) K m (hK i) (hSize i) (cipher i) reference t T family mass
  let ell (neg : Bool) (i : Profile T.card) (a : L i) (_ : Unit) := measure i (left neg i a)
  let rho (neg : Bool) (i : Profile T.card) (b : R i) (_ : Unit) := measure i (right neg i b)
  let value (neg : Bool) (i : Profile T.card) (a : L i) (b : R i) (_ : Unit) := fold i (output neg i a b)
  have hEll (neg : Bool) (i : Profile T.card) (a : L i) (_ : Unit) : 0 ≤ ell neg i a () :=
    rawReference_nonneg P (p i) (N i) K m (hK i) (hSize i) (cipher i) reference t T family (left neg i a) (hPosL neg i a)
  have hRho (neg : Bool) (i : Profile T.card) (b : R i) (_ : Unit) : 0 ≤ rho neg i b () :=
    rawReference_nonneg P (p i) (N i) K m (hK i) (hSize i) (cipher i) reference t T family (right neg i b) (hPosR neg i b)
  have hMassL (i : Profile T.card) (f : F i) :
      (∑ ν : Labels (e i) (z i), ∑ s : Bool, ∑ u : Unit, ell s i (f,ν) u) ≤ (2 : ℝ)^T.card := by
    have h := nativeSourcePristineGraphReference_chargedFrame_le P (p i) (N i) K m (hK i) (hSize i) (hModes i)
      (cipher i) reference (anchor i) t T family false (hNormalized false i)
      (fun s ν => left s i (f,ν)) (hLeft i f)
    simpa only [Fintype.sum_unique,ell,measure] using h
  have hMassR (i : Profile T.card) (g : G i) :
      (∑ ω : Labels (e' i) (z' i), ∑ s : Bool, ∑ u : Unit, rho s i (g,ω) u) ≤ (2 : ℝ)^T.card := by
    have h := nativeSourcePristineGraphReference_chargedFrame_le P (p i) (N i) K m (hK i) (hSize i) (hModes i)
      (cipher i) reference (anchor i) t T family true (hNormalized true i)
      (fun s ω => right s i (g,ω)) (hRight i g)
    simpa only [Fintype.sum_unique,rho,measure] using h
  have hValue (neg : Bool) (i : Profile T.card) (a : L i) (b : R i) (_ : Unit) :
      acceptedL1 (centerAccepted target (value neg i a b ())) ≤
        error * Real.sqrt (ell neg i a () * rho neg i b ()) := by
    have h := nativeSourcePristineGraphRawFold_centered_cauchy P (p i) (N i) K m (hK i) (hSize i) (cipher i)
      reference t T family target error hError (output neg i a b) (left neg i a) (right neg i b)
      (fun bg full outside raw outTags unchecked tail s tags hs =>
        ⟨hPosL neg i a bg full outside raw outTags unchecked tail s tags hs,
          hPosR neg i b bg full outside raw outTags unchecked tail s tags hs,
          hCross neg i a b bg full outside raw outTags unchecked tail s tags hs⟩)
    exact h.2.2
  have h := nativePhysicalCenteredMarkedFrameProfiles active e z e' z' F G (fun _ => Unit)
    hE hZ hE' hZ' hF hG target value ell rho hEll hRho hMassL hMassR error hError hValue
  refine ⟨fun neg => ∑ i : Profile T.card,
    (∑ a : L i, Real.sqrt (ell neg i a ())) * ∑ b : R i, Real.sqrt (rho neg i b ()),?_,?_⟩
  · simpa only [Fintype.sum_unique] using h.1
  · intro neg
    simpa only [Fintype.sum_unique,value] using h.2 neg

end QSampVerif.HNTest.NativeMeasurement
