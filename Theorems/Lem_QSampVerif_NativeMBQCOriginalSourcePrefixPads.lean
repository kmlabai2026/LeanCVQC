import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourcePrefix

set_option autoImplicit false
set_option maxHeartbeats 9200000
set_option maxRecDepth 12300

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement NativeFixedTranscript MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

private theorem orientationProduct_mulVec {J : Type*} [Fintype J] [DecidableEq J]
    (P : J → Matrix Bool Bool ℂ) (ψ : J → Bool → ℂ) :
    orientationProduct P *ᵥ (fun x => ∏ j, ψ j (x j)) = fun x => ∏ j, (P j *ᵥ ψ j) (x j) := by
  funext x
  simp only [Matrix.mulVec,dotProduct,orientationProduct,Matrix.of_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun j (b : Bool) => P j (x j) b * ψ j b)).symm

private theorem nativeSourceMajoritySite_initialPad {r : ℕ} [NeZero r]
    (marks : Finset (RSPTagVertex r)) (s : RSPTagVertex r → Bool) (label : RSPTagVertex r → Axis × Bool)
    (v : RSPTagVertex r) (seedX : Bool) (seedT : ZMod 8) (key : Key)
    (hKey : let u := computationSiteLabel (label v).1 (label v).2
      let b := if v ∈ marks then s v else nativeSourceMajority r marks s
      rspInitialPadKey (if b then u.conjugate else u) seedX seedT = key) :
    let ψ := (computationSiteLabel (label v).1 (label v).2).unpadded
    let φ := padXT key.1 key.2 *ᵥ ψ
    nativeSourceMajorityComputation r marks s label v = Matrix.vecMulVec φ (star φ) := by
  intro ψ φ
  let b := if v ∈ marks then s v else nativeSourceMajority r marks s
  let u := computationSiteLabel (label v).1 (label v).2
  have hActual : nativeSourceMajorityComputation r marks s label v = orientedSourceTagState b (label v) := rfl
  change rspInitialPadKey (if b then u.conjugate else u) seedX seedT = key at hKey
  rw [hActual]
  rcases hLabel : label v with ⟨w,z⟩
  cases hb : b
  · have hk : rspInitialPadKey (computationSiteLabel w z) seedX seedT = key := by
      simpa only [u,hLabel,hb,Bool.false_eq_true,if_false] using hKey
    have h := sourceTagState_initialPad w z seedX seedT
    simpa only [ψ,φ,hLabel,hk,orientedSourceTagState,Bool.false_eq_true,if_false] using h
  · have hk : rspInitialPadKey (computationSiteLabel w z).conjugate seedX seedT = key := by
      simpa only [u,hLabel,hb,if_true] using hKey
    have h := sourceTagState_conjugated_initialPad w z seedX seedT
    simpa only [ψ,φ,hLabel,hk,orientedSourceTagState,if_true,RSPComputationLabel.unpadded_conjugate] using h

/-- An exact local padded density in every active original source slot
gives the actual original graph pad action, keeping every unused cell
and arbitrary reference together. -/
theorem mbqcOriginalSourcePrefixBasis_paddedDensity
    (plans : List MBQCCopyPlan) {r : ℕ} [NeZero r] (hSize : mbqcPlanVertices plans ≤ r*r)
    {S : Type*} [Fintype S] [DecidableEq S] (ρ : Matrix S S ℂ)
    (bank : RSPTagVertex r → Matrix Bool Bool ℂ)
    (plain : Fin (mbqcPlanVertices plans) → Bool → ℂ)
    (keys : List Key) (mask : Str) (V : ClassicalVerifier) (x : Str) (tr : Transcript)
    (hSite : ∀ i : Fin (mbqcPlanVertices plans),
      let key := keys.getD i.val (0,0)
      let φ := padXT key.1 key.2 *ᵥ plain i
      bank (nativeSourceGraphPrefixAddresses hSize (.inl i)) = Matrix.vecMulVec φ (star φ)) :
    let m := mbqcPlanVertices plans
    let R := Qubits (r*r-m) × S
    let addr := nativeSourceGraphPrefixAddresses hSize
    let E := mbqcOriginalSourcePrefixBasis plans hSize S
    let C := mbqcOriginalRosterInputEquiv plans R
    let B := HNTest.RSPMBQCSharedReplay.mbqcOriginalRosterReplay plans keys mask V x tr
    let ψ (u : Qubits m) := ∏ i : Fin m, plain i (u i)
    let reference := orientationProduct (fun i : Fin (r*r-m) => bank (addr (.inr i))) ⊗ₖ ρ
    let clear := (Matrix.vecMulVec ψ (star ψ) ⊗ₖ reference).submatrix C C
    let pad := mbqcOriginalRosterPadBank (mbqcOriginalRosterReplayKeys plans 0 B) (1 : Matrix R R ℂ)
    (orientationProduct bank ⊗ₖ ρ).submatrix E E = pad * clear * padᴴ := by
  intro m R addr E C B ψ reference clear pad
  rw [mbqcOriginalSourcePrefixBasis_product]
  let key (i : Fin m) := keys.getD i.val (0,0)
  let P (i : Fin m) := padXT (key i).1 (key i).2
  let G := orientationProduct P
  let site (i : Fin m) := P i *ᵥ plain i
  have hActive : orientationProduct (fun i : Fin m => bank (addr (.inl i))) =
      Matrix.vecMulVec (G *ᵥ ψ) (star (G *ᵥ ψ)) := by
    have hVector : G *ᵥ ψ = fun u => ∏ i : Fin m, site i (u i) := orientationProduct_mulVec P plain
    rw [hVector,funext hSite]
    ext u v
    simp only [orientationProduct,Matrix.of_apply,Matrix.vecMulVec_apply,Pi.star_apply,star_prod,Finset.prod_mul_distrib,site,P,key]
  have hPad : pad = (G ⊗ₖ (1 : Matrix R R ℂ)).submatrix C C := by
    unfold pad
    rw [mbqcOriginalRosterReplayKeys_input_bank]
    rfl
  change (orientationProduct (fun i : Fin m => bank (addr (.inl i))) ⊗ₖ reference).submatrix C C = _
  rw [hActive,nativeSourceInputPad_dyad,hPad,Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]

/-- All active original source slots have precisely their initial
physical graph pads. Trailing positions of the retained source
square remain in a fixed additional reference factor, with their
actual majority-state tensor. -/
theorem mbqcOriginalSourcePrefixBasis_majority
    (plans : List MBQCCopyPlan) {r : ℕ} [NeZero r] (hSize : mbqcPlanVertices plans ≤ r*r)
    {S : Type*} [Fintype S] [DecidableEq S] (ρ : Matrix S S ℂ)
    (marks : Finset (RSPTagVertex r)) (s : RSPTagVertex r → Bool) (label : RSPTagVertex r → Axis × Bool)
    (seedX : RSPTagVertex r → Bool) (seedT : RSPTagVertex r → ZMod 8)
    (keys : List Key) (mask : Str) (V : ClassicalVerifier) (x : Str) (tr : Transcript)
    (hKey : ∀ i : Fin (mbqcPlanVertices plans),
      let v := nativeSourceGraphPrefixAddresses hSize (.inl i)
      let p := computationSiteLabel (label v).1 (label v).2
      let b := if v ∈ marks then s v else nativeSourceMajority r marks s
      rspInitialPadKey (if b then p.conjugate else p) (seedX v) (seedT v) = keys.getD i.val (0,0)) :
    let m := mbqcPlanVertices plans
    let R := Qubits (r*r-m) × S
    let addr := nativeSourceGraphPrefixAddresses hSize
    let E := mbqcOriginalSourcePrefixBasis plans hSize S
    let C := mbqcOriginalRosterInputEquiv plans R
    let B := HNTest.RSPMBQCSharedReplay.mbqcOriginalRosterReplay plans keys mask V x tr
    let majority := nativeSourceMajorityComputation r marks s label
    let ψ (u : Qubits m) := ∏ i : Fin m,
      (computationSiteLabel (label (addr (.inl i))).1 (label (addr (.inl i))).2).unpadded (u i)
    let reference := orientationProduct (fun i : Fin (r*r-m) => majority (addr (.inr i))) ⊗ₖ ρ
    let clear := (Matrix.vecMulVec ψ (star ψ) ⊗ₖ reference).submatrix C C
    let pad := mbqcOriginalRosterPadBank (mbqcOriginalRosterReplayKeys plans 0 B) (1 : Matrix R R ℂ)
    (orientationProduct majority ⊗ₖ ρ).submatrix E E = pad * clear * padᴴ := by
  intro m R addr E C B majority ψ reference clear pad
  apply mbqcOriginalSourcePrefixBasis_paddedDensity plans hSize ρ majority
    (fun i => (computationSiteLabel (label (addr (.inl i))).1 (label (addr (.inl i))).2).unpadded) keys mask V x tr
  intro i
  let v := addr (.inl i)
  exact nativeSourceMajoritySite_initialPad marks s label v (seedX v) (seedT v) (keys.getD i.val (0,0)) (hKey i)

end

end QSampVerif.HNTest.NativeLabel
