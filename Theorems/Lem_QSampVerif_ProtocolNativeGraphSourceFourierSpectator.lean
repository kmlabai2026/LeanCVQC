import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceSpectatorReference
import Theorems.Lem_QSampVerif_NativeMBQCOriginalPreparationReference

set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 13400

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel Distillation RSPMBQCSharedReplay CCZInjection
open scoped Matrix Classical ComplexOrder

noncomputable section

private abbrev Rows (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, Fin plans[i].shape.rows
private abbrev Vertices (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, MBQCOriginalRosterVertex plans 0 i
private abbrev Labels (x z : ℕ) := (Fin x → ZMod 8) × (Fin z → ZMod 2)
private abbrev Live (plans : List MBQCCopyPlan) := ∀ i, MBQCOriginalRosterCopyWords plans 0 i
private abbrev Unused (plans : List MBQCCopyPlan) (r : ℕ) (S : Type*) := Qubits (r*r-mbqcPlanVertices plans) × S

/-- The Fourier reference calculation can retain the original pure
spectator until the unused first replies are summed. Each raw Bell and
graph branch uses the same physical prover and its actual normalized
source coefficient. The public graph choices may depend on the spectator. -/
theorem protocolNativeGraphSourceFourier_spectatorMean_reference {A I S : Type*}
    [Fintype A] [Fintype I] [Fintype S] {r x z : ℕ} [NeZero r]
    (P : Prover) (plans : List MBQCCopyPlan) (hSize : mbqcPlanVertices plans ≤ r*r) (bellRound cap : ℕ)
    (log : RSPAttemptLog) (conjugate : Bool) (q : RSPTagVertex r → Fin 4) {count bound : ℕ} (hCount : count ≤ bound)
    (Ω : Matrix S S ℂ) (hΩ : Ω.PosSemidef)
    (spectator : I → Matrix (Unused plans r S) (Unused plans r S) ℂ)
    (hMean : (Fintype.card I : ℝ)⁻¹ • ∑ i, spectator i = liveReference (Qubits (r*r-mbqcPlanVertices plans)) Ω)
    (K : Labels x z → Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × S) ℂ)
    (hCols : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (equator : Fin x ↪ Vertices plans) (comp : Fin z ↪ Vertices plans) (selected : A ↪ Rows plans) :
    let bell := P.steps[bellRound]?
    let start := bellRound+1
    let e := mbqcPlanEdgeRounds plans
    let step (j : ℕ) := nativePacketProverStep P (start+j)
    let D := mbqcOriginalRosterCuts plans (Unused plans r S) cap mode step
    let m (j : ℕ) := (D j).width
    let R (j : ℕ) := Qubits (step j).outW.length
    let U := {i : Rows plans // i ∉ Set.range selected}
    let _ : DecidableEq U := Classical.decEq _
    let _ : Fintype U := Fintype.ofFinite _
    ∀ (angles : I → Outcome bell → MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 e)
      (decoded : I → Outcome bell → ∀ j, NativeMeasuredWord (m j))
      (b : I → Outcome bell → MBQCOriginalCopyChoices (fun _ => Bool) 0 e)
      (ψ : I → Outcome bell → MBQCOriginalRosterBasis plans (Unused plans r S) 0 → ℂ)
      (τ : I → Outcome bell → Rows plans → ZMod 4),
    let Ξ (i : I) := if conjugate then (spectator i).map star else spectator i
    let source a w := responseKraus bell ((rspVerifierTagMessage r log).take cap) a *
      protocolNativeGraphSourceEntryCipher plans hSize conjugate q count bound (K w)
    let side i a := mbqcOriginalRosterSourceFourierSide equator comp (source a) (ψ i a)
    let G i a ν := mbqcOriginalPreparationSelectedOperator P plans cap start hCols mode (angles i a) (decoded i a)
      (b i a) (side i a ν) selected (τ i a)
    (Fintype.card I : ℝ)⁻¹ * (∑ i, ∑ a : Outcome bell, if rspTagReplyAccepted r log ((reply bell a).take cap) then
      ∑ ν : Labels x z, ∑ p : mbqcOriginalCoherentCipherHistory R m 0 e,
        ∑ tail : Path P (start+e) (mbqcOriginalTerminalSizes plans).sum,
          ∑ d : U → Bool, refMass (liveReference (A → Bool) (Ξ i)) (G i a ν p tail d)
      else 0) ≤
      (Fintype.card (Labels x z) : ℝ)⁻¹ * ∑ w, refMass (liveReference (RSPTagVertex r → Bool) Ω) (K w) := by
  intro bell start e step D m R U _ _ angles decoded b ψ τ Ξ source side G
  let c := (Fintype.card (Labels x z) : ℝ)⁻¹
  let d := (Fintype.card I : ℝ)⁻¹
  let pass (a : Outcome bell) := rspTagReplyAccepted r log ((reply bell a).take cap)
  let mass (i : I) (a : Outcome bell) (w : Labels x z) := refMass (liveReference (Live plans) (Ξ i)) (source a w)
  have hEach (i : I) (a : Outcome bell) :
      (∑ ν : Labels x z, ∑ p : mbqcOriginalCoherentCipherHistory R m 0 e,
        ∑ tail : Path P (start+e) (mbqcOriginalTerminalSizes plans).sum,
          ∑ j : U → Bool, refMass (liveReference (A → Bool) (Ξ i)) (G i a ν p tail j)) =
      c * ∑ w, mass i a w :=
    mbqcOriginalPreparationSelectedOperator_sourceReference P plans cap start hCols mode (angles i a) (decoded i a)
      (b i a) equator comp (source a) (ψ i a) selected (τ i a) (Ξ i)
  let M (i : I) (a : Outcome bell) (w : Labels x z) := if pass a then mass i a w else 0
  have hPull (i : I) (a : Outcome bell) : (if pass a then c * ∑ w, mass i a w else 0) = c * ∑ w, M i a w := by
    cases h : pass a <;> simp [h,M]
  simp only [hEach]
  change d * (∑ i, ∑ a, if pass a then c * ∑ w, mass i a w else 0) ≤ _
  simp only [hPull,← Finset.mul_sum]
  have hReorder : (∑ i, ∑ a, ∑ w, M i a w) = ∑ w, ∑ i, ∑ a, M i a w := by
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Outcome bell))) (t := Finset.univ (α := Labels x z))]
    exact Finset.sum_comm
  rw [hReorder,← mul_assoc,mul_comm d c,mul_assoc,Finset.mul_sum (s := Finset.univ) (a := d)]
  apply mul_le_mul_of_nonneg_left _ (by unfold c; positivity)
  exact Finset.sum_le_sum fun w _ => protocolNativeGraphSourceEntryCipher_bell_spectatorMean plans hSize bell cap log
    conjugate q hCount Ω hΩ (K w) spectator hMean

end

end QSampVerif.HNTest.NativeMeasurement
