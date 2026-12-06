import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceFourierSpectator
import Theorems.Lem_QSampVerif_NativeMBQCOriginalMarkedDescriptions
import Theorems.Lem_QSampVerif_DistillationOuterSchedule

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 14100
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel Distillation RSPMBQCSharedReplay CCZInjection
open NativeLabel.MarkedSourcePrepass
open scoped Matrix Classical ComplexOrder

private abbrev Rows (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, Fin plans[i].shape.rows
private abbrev Vertices (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, MBQCOriginalRosterVertex plans 0 i
private abbrev Labels (x z : ℕ) := (Fin x → ZMod 8) × (Fin z → ZMod 2)
private abbrev Unused (plans : List MBQCCopyPlan) (r : ℕ) (S : Type*) := Qubits (r*r-mbqcPlanVertices plans) × S

/-- The complete positive physical Fourier reference after Bell and
graph is bounded by the original independent source first-axis mean.
The measured marked-reply condition is included in the same original
source coefficient that propagates through every physical response. -/
theorem protocolNativeGraphSourceFourier_axisReference {A I S : Type*}
    [Fintype A] [Fintype I] [Fintype S] {r x z : ℕ} [NeZero r]
    (P : Prover) (plans : List MBQCCopyPlan) (hSize : mbqcPlanVertices plans ≤ r*r) (bellRound cap : ℕ)
    (log : RSPAttemptLog) (conjugate : Bool) (q : RSPTagVertex r → Fin 4) {count bound : ℕ} (hCount : count ≤ bound)
    (Ω : Matrix S S ℂ) (hΩ : Ω.PosSemidef)
    (spectator : I → Matrix (Unused plans r S) (Unused plans r S) ℂ)
    (hMean : (Fintype.card I : ℝ)⁻¹ • ∑ i, spectator i = liveReference (Qubits (r*r-mbqcPlanVertices plans)) Ω)
    (K : Labels x z → Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × S) ℂ)
    (hCols : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (equator : Fin x ↪ Vertices plans) (comp : Fin z ↪ Vertices plans) (selected : A ↪ Rows plans)
    (sourceMode : Fin (mbqcPlanVertices plans) → Bool)
    (cipher : (Fin (mbqcPlanVertices plans) → Axis) → Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × S) ℂ)
    (guard : MBQCOriginalRosterKeys plans 0 → Prop) [DecidablePred guard]
    (hK : ∀ book, K (mbqcOriginalRosterSourceDescriptions equator comp book) = if guard book then cipher (fun j =>
      (nativeSourceComputationKeyAxisReply (sourceMode j) (mbqcOriginalRosterInputKeysEquiv plans book j)).1) else 0) :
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
      (Fintype.card (Fin (mbqcPlanVertices plans) → Qubits 2) : ℝ)⁻¹ * ∑ axis : Fin (mbqcPlanVertices plans) → Qubits 2,
        refMass (liveReference (RSPTagVertex r → Bool) Ω) (cipher (fun j =>
          (if sourceMode j then RSPComputationMode.computational else .equatorial).axis (bitsEquivFin 2 (axis j)))) := by
  intro bell start e step D m R U _ _ angles decoded b ψ τ Ξ source side G
  have hRef := protocolNativeGraphSourceFourier_spectatorMean_reference P plans hSize bellRound cap log conjugate q hCount Ω
    hΩ spectator hMean K hCols mode equator comp selected angles decoded b ψ τ
  exact hRef.trans (mbqcOriginalRosterSourceDescriptions_axisReference equator comp sourceMode
    (liveReference (RSPTagVertex r → Bool) Ω) (QSampVerif.Distillation.liveReference_pos Ω hΩ) cipher guard K hK)

end QSampVerif.HNTest.NativeMeasurement
