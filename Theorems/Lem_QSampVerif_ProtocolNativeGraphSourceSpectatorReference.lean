import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceReference
import Theorems.Lem_QSampVerif_FactorizableInputMass

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12600

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel Distillation RSPMBQCSharedReplay
open scoped Matrix Kronecker Classical ComplexOrder

noncomputable section

private abbrev Live (plans : List MBQCCopyPlan) := ∀ i, MBQCOriginalRosterCopyWords plans 0 i
private abbrev Unused (plans : List MBQCCopyPlan) (r : ℕ) := Qubits (r*r-mbqcPlanVertices plans)

private theorem liveReference_mean {I S : Type*} [Fintype I] (A : Type*) [Fintype A] [DecidableEq A]
    (c : ℝ) (Ω : I → Matrix S S ℂ) :
    (c : ℂ) • ∑ i, liveReference A (Ω i) = liveReference A (c • ∑ i, Ω i) := by
  have hSum : liveReference A (∑ i, Ω i) = ∑ i, liveReference A (Ω i) := by
    ext ⟨a,s⟩ ⟨b,t⟩
    simp only [liveReference,Matrix.kronecker_apply,Matrix.sum_apply,Finset.mul_sum]
  unfold liveReference at hSum ⊢
  rw [Matrix.kronecker_smul,hSum]
  rfl

/-- The sum over the physical Bell guard can use the pure original
spectator in each cell. Once its independent unused first replies
are averaged, the same complete source reference bounds the result. -/
theorem protocolNativeGraphSourceEntryCipher_bell_spectatorMean {I S : Type*} [Fintype I] [Fintype S]
    {n r : ℕ} [NeZero r] (plans : List MBQCCopyPlan) (hSize : mbqcPlanVertices plans ≤ r*r)
    (step : Option (RoundStep n)) (cap : ℕ) (log : RSPAttemptLog) (conjugate : Bool)
    (q : RSPTagVertex r → Fin 4) {count bound : ℕ} (hCount : count ≤ bound)
    (Ω : Matrix S S ℂ) (hΩ : Ω.PosSemidef)
    (K : Matrix (Qubits n) ((RSPTagVertex r → Bool) × S) ℂ)
    (spectator : I → Matrix (Unused plans r × S) (Unused plans r × S) ℂ)
    (hMean : (Fintype.card I : ℝ)⁻¹ • ∑ i, spectator i = liveReference (Unused plans r) Ω) :
    let coeff := protocolNativeGraphSourceEntryCipher plans hSize conjugate q count bound K
    let Ξ (i : I) := if conjugate then (spectator i).map star else spectator i
    let msg := (rspVerifierTagMessage r log).take cap
    (Fintype.card I : ℝ)⁻¹ * (∑ i, ∑ a : Outcome step,
      if rspTagReplyAccepted r log ((reply step a).take cap) then
        refMass (liveReference (Live plans) (Ξ i)) (responseKraus step msg a * coeff) else 0) ≤
      refMass (liveReference (RSPTagVertex r → Bool) Ω) K := by
  intro coeff Ξ msg
  let c := (Fintype.card I : ℝ)⁻¹
  let Ω' := if conjugate then Ω.map star else Ω
  let G (a : Outcome step) := responseKraus step msg a * coeff
  let pass (a : Outcome step) := rspTagReplyAccepted r log ((reply step a).take cap)
  have hMix : c • ∑ i, Ξ i = liveReference (Unused plans r) Ω' := by
    cases conjugate
    · exact hMean
    · have h := congrArg (fun X : Matrix (Unused plans r × S) (Unused plans r × S) ℂ => X.map star) hMean
      change c • ∑ i, (spectator i).map star = liveReference (Unused plans r) (Ω.map star)
      rw [liveReference_mapStar] at h
      change (((c : ℂ) • ∑ i, spectator i)).map star = _ at h
      rw [nativeMatrix_mapStar_smul,nativeMatrix_mapStar_sum] at h
      rw [show star (c : ℂ) = (c : ℂ) from Complex.conj_ofReal c] at h
      exact h
  have hEach (a : Outcome step) :
      c * (∑ i, if pass a then refMass (liveReference (Live plans) (Ξ i)) (G a) else 0) =
        if pass a then refMass (liveReference (Live plans) (liveReference (Unused plans r) Ω')) (G a) else 0 := by
    cases h : pass a
    · simp
    · simp only [if_true]
      rw [← refMass_sum,← refMass_realScale,liveReference_mean (Live plans) c Ξ,hMix]
  change c * (∑ i, ∑ a, if pass a then refMass (liveReference (Live plans) (Ξ i)) (G a) else 0) ≤ _
  rw [Finset.sum_comm,Finset.mul_sum]
  simp only [hEach]
  exact protocolNativeGraphSourceEntryCipher_bell_reference plans hSize step cap log conjugate q hCount Ω hΩ K

end

end QSampVerif.HNTest.NativeMeasurement
