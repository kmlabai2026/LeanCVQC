import Theorems.Lem_QSampVerif_ProtocolNativePristineLowEventual
import Theorems.Lem_QSampVerif_ProtocolNativePristineMixedReferenceMass
import Theorems.Lem_QSampVerif_ProtocolNativeSourceSetupAverage
import Theorems.Lem_QSampVerif_ProtocolPreparationDecay
import Theorems.Lem_QSampVerif_ProtocolNativePristineRankedProfileRead

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 14600
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeLabel.MarkedSourcePrepass
open scoped Classical

attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape commonInput protocolScale

/-- The original mixed-reference budget holds eventually and uniformly
for every actual ranked source tape of the original compiled verifier.
The same threshold supplies both arms and all marked source families. -/
theorem protocolNativePristineMixedReferenceMass_eventually
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hS : S.Efficient) (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hProj : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hFrontPPT : front.IsPPT) (hCap : V.msgBound = front.msgBound)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (reference : Question 9) (hRef : reference.jointSize ≤ 3)
    {η : ℕ → ℝ} (hη : ∀ μ, 0 < η μ) (hSecurity : QFHEPowerSecurity S b η) (q : Polynomial ℕ) :
    ∃ threshold : ℕ, ∀ lam C, threshold ≤ lam → ∀ P : Prover, P.size ≤ q.eval (lam+C.encode.length) →
      let x := commonInput lam C
      front.rounds x ≤ V.rounds x →
      ∀ tape : Str,
      let plans := protocolRosterPlansFromTape lam C (offset x).length tape
      let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
      let valid : p.Valid := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
      let _ : NeZero p.side := ⟨valid.2.2.2.1.ne'⟩
      let N := rspAttemptCount p.calibration p.modes.length p.defect
      ∀ (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits)
        (T : Finset (Fin p.modes.length)) (f : ↥T → SourceDefectFamily), T.card < p.defect →
      ∀ right, nativeSourceCanonicalPristineMixedReferenceMass (S := S) P p N valid.2.2.2.2 setupCoins
        (fun _ => default) reference (fun _ => 0) T f right ∈ Set.Icc 0 1 := by
  have hReference := reference.fixedCode_length _ (reference.code_fits_of_jointSize hRef)
  obtain ⟨bellThreshold,hBell⟩ := protocolNativePristineLowWindow_eventually
    hS hη hSecurity hFrontPPT hFront hProj hSuffix hPrior hCap hNext reference hReference q
  obtain ⟨correctThreshold,hCorrect⟩ := protocolPreparationError_eventually_with_finish (V := front)
    η (fun μ => (hη μ).le)
    (fun budget loss => by
      obtain ⟨threshold,hSecure⟩ := hSecurity budget loss
      exact ⟨threshold,fun μ hμ => (hSecure μ hμ).2⟩) hFrontPPT hFront
  refine ⟨max bellThreshold correctThreshold,?_⟩
  intro lam C hLam P hP x hTime tape plans p valid inst N setupCoins T f hT arm
  let _ : NeZero p.side := inst
  let μ := protocolScale lam C.encode.length
  have hTimeCorrect := hCorrect lam C ((le_max_right _ _).trans hLam)
  obtain ⟨advice⟩ := protocolNativeSourcePreparedAdvice hFront hCap lam C (η μ) hTimeCorrect.2.1 hTimeCorrect.1
  have hSecurityDepth : (p.security,p.depth) = (μ^b,protocolSourceDepth) := by
    unfold p protocolPreparationFrontSetup rspSetupFromModes
    rfl
  have hWidth : p.security = μ^b := congrArg Prod.fst hSecurityDepth
  have hDepth : p.depth = protocolSourceDepth := congrArg Prod.snd hSecurityDepth
  let originalAdvice : RSPPreparedSourceAdvice S p.security p.depth (V.msgBound x) := by
    rw [hWidth,hDepth]
    exact advice
  let code : Str → Option Unit := fun _ => none
  let weight : Unit → ℝ := fun _ => 0
  have hBound := hBell lam C tape ((le_max_left _ _).trans hLam) P hP p rfl originalAdvice code weight
    (fun _ => ⟨le_rfl,zero_le_one⟩) hTime
  rw [nativeSourceCanonicalPristineMixedReferenceMass_eq]
  exact hBound.2.2 setupCoins T f hT arm

private theorem mixedReference_onModeCount {S : QFHEScheme} (P : Prover) (p : RSPPublicSetup) [NeZero p.side]
    (K : ℕ) (hModes : p.modes.length = K) (hK : K = p.side*p.side) (reference : Question 9)
    (base : ∀ (setup : Fin (rspAttemptCount p.calibration p.modes.length p.defect) → NativeSourceSetupWithoutTags p.bits)
      (T : Finset (Fin p.modes.length)) (f : ↥T → SourceDefectFamily), T.card < p.defect →
      ∀ arm, nativeSourceCanonicalPristineMixedReferenceMass (S := S) P p
        (rspAttemptCount p.calibration p.modes.length p.defect) (hModes.trans hK) setup
        (fun _ => default) reference (fun _ => 0) T f arm ∈ Set.Icc 0 1) :
    let N := rspAttemptCount p.calibration K p.defect
    ∀ (setup : Fin N → NativeSourceSetupWithoutTags p.bits) (T : Finset (Fin K))
      (f : ↥T → SourceDefectFamily), T.card < p.defect → ∀ arm,
    let moved := nativeSourceCastFamily hModes.symm T f
    nativeSourceCanonicalPristineMixedReferenceMass (S := S) P p N (hModes.trans hK) setup
      (fun _ => default) reference (fun _ => 0) moved.1 moved.2 arm ≤ 1 := by
  subst K
  intro N setup T f hT arm moved
  exact (base setup T f hT arm).2

/-- Every profile of the actual original ranked average uses the same
unit normalization for the two physical source references. -/
theorem protocolNativePristineRankedProfileReference_eventually
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hS : S.Efficient) (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hProj : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hFrontPPT : front.IsPPT) (hCap : V.msgBound = front.msgBound)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (reference : Question 9) (hRef : reference.jointSize ≤ 3)
    {η : ℕ → ℝ} (hη : ∀ μ, 0 < η μ) (hSecurity : QFHEPowerSecurity S b η) (q : Polynomial ℕ) :
    ∃ threshold : ℕ, ∀ lam C, threshold ≤ lam → ∀ P : Prover, P.size ≤ q.eval (lam+C.encode.length) →
    let x := commonInput lam C
    let d := 8*protocolScale lam C.encode.length
    let pub := protocolPreparationPublicSetup lam C
    let K := pub.side*pub.side
    front.rounds x ≤ V.rounds x →
    ∀ (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily), T.card < d → ∀ i : Fin T.card → Bool,
    let tape := protocolNativePristineRankedProfileTape (family lam C) b lam C (suffix x).length (offset x).length T i
    let plans := protocolRosterPlansFromTape lam C (offset x).length tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let valid := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
    let _ : NeZero p.side := ⟨valid.2.2.2.1.ne'⟩
    let fit := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans
      (protocolRosterPlansFromTape_geometry lam C (offset x).length tape)).1
    let hK : K = p.side*p.side := congrArg (fun n : ℕ => n*n) fit
    let hModes : p.modes.length = K := valid.2.2.2.2.trans hK.symm
    let N := rspAttemptCount p.calibration K p.defect
    ∀ arm (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits),
    let marked := nativeSourceCastFamily hModes.symm T f
    nativeSourceCanonicalPristineMixedReferenceMass (S := S) P p N (hModes.trans hK)
      setupCoins (fun _ => default) reference (fun _ => 0) marked.1 marked.2 arm ≤ 1 := by
  obtain ⟨threshold,hNorm⟩ := protocolNativePristineMixedReferenceMass_eventually hS hFront hProj hSuffix hFrontPPT hCap
    hPrior hNext reference hRef hη hSecurity q
  refine ⟨threshold,?_⟩
  intro lam C hLam P hP x d pub K hTime T f hT i tape plans p valid inst fit hK hModes N arm setupCoins marked
  let _ : NeZero p.side := inst
  have hDefect : p.defect = d := by
    unfold p protocolPreparationFrontSetup rspSetupFromModes
    rfl
  have hT' : T.card < p.defect := hDefect.symm ▸ hT
  have hAt := hNorm lam C hLam P hP hTime tape
  exact mixedReference_onModeCount P p K hModes hK reference hAt setupCoins T f hT' arm

end QSampVerif.HNTest.NativeMeasurement
