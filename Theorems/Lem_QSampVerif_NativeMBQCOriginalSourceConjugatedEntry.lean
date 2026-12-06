import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourceConjugatedPrefix
import Theorems.Lem_QSampVerif_NativeSourceConjugatedCross

set_option autoImplicit false
set_option maxHeartbeats 10500000
set_option maxRecDepth 12700

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement NativeFixedTranscript MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev SourceReference (n r : ℕ) := Qubits n × (RSPTagVertex r × Fin 8 → Bool)
private abbrev GraphReference (n r m : ℕ) := Qubits (r*r-m) × SourceReference n r

/-- The same original low-minority source core, in the conjugated majority
sector, supplies the literal original padded MBQC prefix after complex conjugation. Each fixed
minority tape gives paired native Kraus operators on that exact graph
and source reference, with all complete original raw paths retained. -/
theorem NativeSourceOrientationHistory.signedCoreDensity_conjugatedGraphPrefix
    {S : QFHEScheme} {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (X : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (hMajority : nativeSourceMajority r marks (X.orientation marks) = true)
    (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ)
    (trailing : Matrix (Qubits (nativeSourceWidth n (r*r))) (Qubits (nativeSourceWidth n (r*r))) ℂ)
    (t : ℕ) (ht : tagMinority marks (X.orientation marks) ≤ t)
    (plans : List MBQCCopyPlan) (hSize : mbqcPlanVertices plans ≤ r*r)
    (tape mask : Str) (V : ClassicalVerifier) (x : Str) (tr : Transcript) :
    let m := mbqcPlanVertices plans
    let Ref := SourceReference n r
    let R := GraphReference n r m
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    let E := nativeSourceMajorityOperatorBasis n r
    let F := mbqcOriginalSourcePrefixBasis plans hSize Ref
    let C := mbqcOriginalRosterInputEquiv plans R
    let addr := nativeSourceGraphPrefixAddresses hSize
    let s := X.graphBankOrientation marks true
    let labels (v : RSPTagVertex r) (j : Fin 9) := X.graphLabels marks a v j
    let tags := orientationProduct (fun p : RSPTagVertex r × Fin 8 => orientedSourceTagState (s p.1) (labels p.1 p.2.succ))
    let ρ := X.input ⊗ₖ tags
    let majority := nativeSourceMajorityComputation r marks s (fun v => labels v 0)
    let U := nativeSourceMinoritySites r marks s
    let hSmall : tagMinority marks s ≤ t := (X.graphBankOrientation_minority marks true).trans_le ht
    let hU : U.card ≤ t := (nativeSourceMinoritySites_card r marks s).trans_le hSmall
    let qOf (q : Fin t → Fin 4) := (minorityOrientationTape U hU q).1
    let Q (q : Fin t → Fin 4) := orientationPauliProduct fun v => if h : v ∈ U then qOf q ⟨v,h⟩ else 0
    let factor := (Real.sqrt ((2 : ℝ)^U.card / (2 : ℝ)^t) : ℂ)
    let sign (q : Fin t → Fin 4) := ∏ i : U, orientationPauliSign (qOf q i)
    let cipher (op : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth n (i.val+1)))
        (Qubits (nativeSourceWidth n i.val)) ℂ) (q : Fin t → Fin 4) :=
      fun p => (factor • (((nativeSourceOrientationPathOperator X.calls D I op X.copied trailing p).submatrix id E) *
        (Q q ⊗ₖ (1 : Matrix Ref Ref ℂ)))).map star |>.submatrix id F
    let keys := rspMBQCKeyList (X.log.withCheckedTags r marks a) m tape
    let B := HNTest.RSPMBQCSharedReplay.mbqcOriginalRosterReplay plans keys mask V x tr
    let ψ (w : Qubits m) := ∏ i : Fin m,
      (computationSiteLabel (labels (addr (.inl i)) 0).1 (labels (addr (.inl i)) 0).2).unpadded (w i)
    let reference := (orientationProduct (fun i : Fin (r*r-m) => majority (addr (.inr i)))).map star ⊗ₖ ρ.map star
    let clear := (Matrix.vecMulVec ψ (star ψ) ⊗ₖ reference).submatrix C C
    let pad := mbqcOriginalRosterPadBank (mbqcOriginalRosterReplayKeys plans 0 B) (1 : Matrix R R ℂ)
    (X.signedCoreDensity marks a right trailing).map star =
      ((2 : ℂ)^t * ((4 : ℂ)^t)⁻¹) • ∑ q : Fin t → Fin 4, sign q •
        nativeSourceCrossLinear (cipher X.defect q) (cipher right q) (pad * clear * padᴴ) := by
  intro m Ref R D E F C addr s labels tags ρ majority U hSmall hU qOf Q factor sign cipher keys B ψ reference clear pad
  let K := fun p => (nativeSourceOrientationPathOperator X.calls D I X.defect X.copied trailing p).submatrix id E
  let L := fun p => (nativeSourceOrientationPathOperator X.calls D I right X.copied trailing p).submatrix id E
  let comp := orientationProduct (fun v => orientedSourceTagState (s v) (labels v 0))
  have hRaw : X.signedCoreDensity marks a right trailing = nativeSourceCrossLinear K L (comp ⊗ₖ ρ) :=
    X.signedCoreDensity_graphComputationAt marks a true right trailing
  have hMinority := nativeSourceCrossLinear_majorityTape_normalized marks s (fun v => labels v 0) K L ρ t hSmall
  let KQ (q : Fin t → Fin 4) := fun p => factor • (K p * (Q q ⊗ₖ (1 : Matrix Ref Ref ℂ)))
  let LQ (q : Fin t → Fin 4) := fun p => factor • (L p * (Q q ⊗ₖ (1 : Matrix Ref Ref ℂ)))
  change nativeSourceCrossLinear K L (comp ⊗ₖ ρ) =
    ((2 : ℂ)^t * ((4 : ℂ)^t)⁻¹) • ∑ q : Fin t → Fin 4, sign q •
      nativeSourceCrossLinear (KQ q) (LQ q) (orientationProduct majority ⊗ₖ ρ) at hMinority
  have hPad : ((orientationProduct majority).map star ⊗ₖ ρ.map star).submatrix F F = pad * clear * padᴴ :=
    X.graphConjugatedMajority_prefix marks a hMajority plans hSize ρ tape mask V x tr
  have hEach (q : Fin t → Fin 4) :
      (nativeSourceCrossLinear (KQ q) (LQ q) (orientationProduct majority ⊗ₖ ρ)).map star =
        nativeSourceCrossLinear (cipher X.defect q) (cipher right q) (pad * clear * padᴴ) := by
    rw [nativeSourceCrossLinear_mapStar,nativeMatrix_mapStar_kronecker,
      nativeSourceCrossLinear_reindex F,hPad]
  rw [hRaw,hMinority]
  have hSign (q : Fin t → Fin 4) : star (sign q) = sign q := by
    simpa only [sign,pow_zero,div_one,one_smul] using nativeSourceMinorityWeight_mapStar (qOf q) 0 0
  simp only [nativeMatrix_mapStar_smul,nativeMatrix_mapStar_sum,hEach,hSign]
  change (starRingEnd ℂ) ((2 : ℂ)^t * ((4 : ℂ)^t)⁻¹) • _ = _
  simp only [map_mul,map_pow,map_inv₀,map_ofNat]

end

end QSampVerif.HNTest.NativeLabel
