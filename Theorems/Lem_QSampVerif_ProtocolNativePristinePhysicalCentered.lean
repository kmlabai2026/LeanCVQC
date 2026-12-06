import Theorems.Lem_QSampVerif_ProtocolNativePristinePhysicalProfileCellAssembly
import Theorems.Lem_QSampVerif_ProtocolNativePristineMixedReferenceEventual

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 13200
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeLabel.MarkedSourcePrepass RealCompilerLayout
open scoped Classical

attribute [local irreducible] protocolPreparationPublicSetup protocolPreparationFrontSetup
  protocolRosterPlansFromTape commonInput protocolScale TargetCircuit.encode

/-- The original normalized source reference and the exact finite
profile fold reduce centered soundness to the physical paired graph
and forest estimate on each admitted source cell. -/
theorem protocolNativePristineCenteredAt_eventually_of_profileCells
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hS : S.Efficient) (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hProj : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hDecoded : ProtocolNativeSourceDecodedCallbacks S b V suffix offset family)
    (hFrontPPT : front.IsPPT) (hCap : V.msgBound = front.msgBound)
    (hAcceptFront : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (reference : Question 9) (hRef : reference.jointSize ≤ 3)
    {η : ℕ → ℝ} (hη : ∀ μ, 0 < η μ) (hSecurity : QFHEPowerSecurity S b η) (budget : Polynomial ℕ) :
    ∃ threshold : ℕ, ∀ lam C, threshold ≤ lam → ∀ P : Prover, P.size ≤ budget.eval (lam+C.encode.length) →
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let d := 8*μ
    let pub := protocolPreparationPublicSetup lam C
    let K := pub.side*pub.side
    let compiled := compiledTargetCircuit lam C
    let err := 4*(16 : ℝ)^d*nativeFactorizableError (protocolPreparationJobs lam C).length
      (protocolNativeCheckedBitCap lam C) (3^Nat.clog 3 (μ^3)) (μ^3 : ℕ)
    front.rounds x ≤ prior.rounds x → V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    (∀ (T : Finset (Fin K)), T.card < d → ∀ f majority pauli word,
      ProtocolNativePristineRankedAttainedProfileCellWitnesses (S := S) (b := b) front prior V suffix offset family
        lam C P reference compiled.outW.length T f majority pauli word compiled.outputDist err) →
    ProtocolNativePristineCenteredAt S b V suffix offset family lam C P reference := by
  obtain ⟨threshold,normalized⟩ := protocolNativePristineRankedProfileReference_eventually hS hFront hProj hSuffix
    hFrontPPT hCap hAcceptFront hNext reference hRef hη hSecurity budget
  refine ⟨threshold,?_⟩
  intro lam C hLarge P hBudget x μ d pub K compiled err hClockFront hClockTarget hAcceptPrior hCells
  have hClock : front.rounds x ≤ V.rounds x := hClockFront.trans (hClockTarget.symm ▸ Nat.le_add_right ..)
  have hError : 0 ≤ err := by unfold err nativeFactorizableError; positivity
  refine protocolNativePristineCenteredAt_of_localProfileEstimates hFront hSuffix hDecoded hCap hAcceptFront hNext
    lam C P reference hClockFront hClockTarget hAcceptPrior ?_
  intro T hT f majority pauli word
  have hRefs := normalized lam C hLarge P hBudget hClock T f hT
  have hNormalized : ProtocolNativePristineRankedPhysicalProfileReferenceNormalized (S := S) (b := b)
      front prior V suffix offset family lam C P reference compiled.outW.length T f majority pauli word compiled.outputDist err :=
    fun arm i setup => hRefs i arm setup
  have hAt := protocolNativePristineRankedLocalProfileEstimate_fromCells (S := S) (b := b) front prior V suffix offset family
    lam C P reference compiled.outW.length T f majority pauli word compiled.outputDist err hError
  have hWitness := protocolNativePristineRankedProfileCellWitnesses_of_attained (S := S) (b := b) front prior V suffix offset family
    lam C P reference compiled.outW.length T f majority pauli word compiled.outputDist err
    (hCells T hT f majority pauli word)
  exact hAt hNormalized hWitness

end QSampVerif.HNTest.NativeMeasurement
