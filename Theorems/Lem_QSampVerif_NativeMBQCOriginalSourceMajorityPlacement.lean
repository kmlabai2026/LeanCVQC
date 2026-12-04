import Theorems.Lem_QSampVerif_NativeSourceMajorityInput
import Theorems.Lem_QSampVerif_NativeMBQCOriginalInputChart

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 11800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement NativeFixedTranscript MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

/-- Reindex the entire original roster to its original source ordinals,
preserving the graph's actual assignment from copies, rows and columns
to the retained source log. -/
def mbqcOriginalSourceMajorityInputEquiv (plans : List MBQCCopyPlan) {r : ℕ} [NeZero r]
    (hSites : mbqcPlanVertices plans = r*r) (S : Type*) :
    MBQCOriginalRosterBasis plans S 0 ≃ (RSPTagVertex r → Bool) × S :=
  (mbqcOriginalRosterInputEquiv plans S).trans
    ((Equiv.arrowCongr ((finCongr hSites).trans (rspTagVertexOrder r).symm) (Equiv.refl Bool)).prodCongr
      (Equiv.refl S))

/-- The original ordered source key table attaches its exact long pad
to each supplied majority computation coordinate, and acts trivially
on the full entangled source reference. -/
theorem mbqcOriginalSourceMajorityInputEquiv_pad
    (plans : List MBQCCopyPlan) {r : ℕ} [NeZero r] (hSites : mbqcPlanVertices plans = r*r)
    (S : Type*) [DecidableEq S] (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (tr : Transcript) (sourceKey : RSPTagVertex r → Key)
    (hKey : ∀ v, sourceKey v = keys.getD (rspTagVertexOrder r v).val (0,0)) :
    let B := HNTest.RSPMBQCSharedReplay.mbqcOriginalRosterReplay plans keys mask V x tr
    let E := mbqcOriginalSourceMajorityInputEquiv plans hSites S
    let G := orientationProduct (fun v => padXT (sourceKey v).1 (sourceKey v).2)
    mbqcOriginalRosterPadBank (mbqcOriginalRosterReplayKeys plans 0 B) (1 : Matrix S S ℂ) =
      (G ⊗ₖ (1 : Matrix S S ℂ)).submatrix E E := by
  intro B E G
  rw [mbqcOriginalRosterReplayKeys_input_bank]
  let s := mbqcOriginalRosterInputEquiv plans S
  let addr := (finCongr hSites).trans (rspTagVertexOrder r).symm
  ext u v
  let coeff (w : RSPTagVertex r) := padXT (sourceKey w).1 (sourceKey w).2
    ((s u).1 (addr.symm w)) ((s v).1 (addr.symm w))
  have hCoeff (i : Fin (mbqcPlanVertices plans)) : sourceKey (addr i) = keys.getD i.val (0,0) := by
    rw [hKey]
    change keys.getD (rspTagVertexOrder r ((rspTagVertexOrder r).symm ((finCongr hSites) i))).val (0,0) = _
    rw [Equiv.apply_symm_apply]
    rfl
  have hProd : (∏ w, coeff w) = ∏ i : Fin (mbqcPlanVertices plans), padXT
      (keys.getD i.val (0,0)).1 (keys.getD i.val (0,0)).2 ((s u).1 i) ((s v).1 i) := by
    rw [← addr.prod_comp coeff]
    simp only [coeff,Equiv.symm_apply_apply,hCoeff]
  change ((∏ i : Fin (mbqcPlanVertices plans), padXT (keys.getD i.val (0,0)).1 (keys.getD i.val (0,0)).2
    ((s u).1 i) ((s v).1 i)) * (1 : Matrix S S ℂ) (s u).2 (s v).2) =
      (∏ w, coeff w) * (1 : Matrix S S ℂ) (s u).2 (s v).2
  rw [hProd]

theorem nativeSourceInputPad_dyad {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (G : Matrix A A ℂ) (ψ : A → ℂ) (ρ : Matrix B B ℂ) :
    Matrix.vecMulVec (G *ᵥ ψ) (star (G *ᵥ ψ)) ⊗ₖ ρ =
      (G ⊗ₖ (1 : Matrix B B ℂ)) * (Matrix.vecMulVec ψ (star ψ) ⊗ₖ ρ) * (G ⊗ₖ (1 : Matrix B B ℂ))ᴴ := by
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]

/-- The supplied majority state becomes an original graph plaintext
product encrypted by the literal graph pad book, with the same
arbitrary reference density and original source ordering. -/
theorem mbqcOriginalSourceMajorityInput_density
    (plans : List MBQCCopyPlan) {r : ℕ} [NeZero r] (hSites : mbqcPlanVertices plans = r*r)
    {S : Type*} [Fintype S] [DecidableEq S] (ρ : Matrix S S ℂ)
    (marks : Finset (RSPTagVertex r)) (s : RSPTagVertex r → Bool) (label : RSPTagVertex r → Axis × Bool)
    (seedX : RSPTagVertex r → Bool) (seedT : RSPTagVertex r → ZMod 8)
    (keys : List Key) (mask : Str) (V : ClassicalVerifier) (x : Str) (tr : Transcript)
    (hKey : ∀ v, let p := computationSiteLabel (label v).1 (label v).2
      let orient := if v ∈ marks then s v else nativeSourceMajority r marks s
      rspInitialPadKey (if orient then p.conjugate else p) (seedX v) (seedT v) =
        keys.getD (rspTagVertexOrder r v).val (0,0)) :
    let E := mbqcOriginalSourceMajorityInputEquiv plans hSites S
    let B := HNTest.RSPMBQCSharedReplay.mbqcOriginalRosterReplay plans keys mask V x tr
    let ψ (k : RSPTagVertex r → Bool) := ∏ v, (computationSiteLabel (label v).1 (label v).2).unpadded (k v)
    let clear := (Matrix.vecMulVec ψ (star ψ) ⊗ₖ ρ).submatrix E E
    let pad := mbqcOriginalRosterPadBank (mbqcOriginalRosterReplayKeys plans 0 B) (1 : Matrix S S ℂ)
    (orientationProduct (nativeSourceMajorityComputation r marks s label) ⊗ₖ ρ).submatrix E E =
      pad * clear * padᴴ := by
  intro E B ψ clear pad
  let key (v : RSPTagVertex r) := let p := computationSiteLabel (label v).1 (label v).2
    let orient := if v ∈ marks then s v else nativeSourceMajority r marks s
    rspInitialPadKey (if orient then p.conjugate else p) (seedX v) (seedT v)
  let G := orientationProduct (fun v => padXT (key v).1 (key v).2)
  have hState : orientationProduct (nativeSourceMajorityComputation r marks s label) =
      Matrix.vecMulVec (G *ᵥ ψ) (star (G *ᵥ ψ)) :=
    nativeSourceMajorityComputation_initialPad r marks s label seedX seedT
  have hPad : pad = (G ⊗ₖ (1 : Matrix S S ℂ)).submatrix E E :=
    mbqcOriginalSourceMajorityInputEquiv_pad plans hSites S keys mask V x tr key hKey
  rw [hState,nativeSourceInputPad_dyad,hPad,Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]

end

end QSampVerif.HNTest.NativeLabel
