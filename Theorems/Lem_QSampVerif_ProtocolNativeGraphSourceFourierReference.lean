import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceReference
import Theorems.Lem_QSampVerif_NativeMBQCOriginalPreparationReference

set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 13500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript RSPMBQCSharedReplay Distillation CCZInjection
open scoped Matrix Classical ComplexOrder

noncomputable section

private abbrev Rows (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, Fin plans[i].shape.rows
private abbrev Vertices (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, MBQCOriginalRosterVertex plans 0 i
private abbrev Labels (x z : ℕ) := (Fin x → ZMod 8) × (Fin z → ZMod 2)
private abbrev Live (plans : List MBQCCopyPlan) := ∀ i, MBQCOriginalRosterCopyWords plans 0 i
private abbrev Unused (plans : List MBQCCopyPlan) (r : ℕ) (S : Type*) := Qubits (r*r-mbqcPlanVertices plans) × S

/-- The physical Bell response and the Fourier transform of the
original graph and terminal preparation together consume at most the
average source reference. The supplied prover is the one physically
replayed throughout, including when the source coefficient is conjugated.
Graph and terminal coins are fixed in each Fourier transform. -/
theorem protocolNativeGraphSourceFourier_reference {A S : Type*} [Fintype A] [Fintype S]
    {r x z : ℕ} [NeZero r] (P : Prover) (plans : List MBQCCopyPlan)
    (hSize : mbqcPlanVertices plans ≤ r*r) (bellRound cap : ℕ) (log : RSPAttemptLog)
    (conjugate : Bool) (q : RSPTagVertex r → Fin 4) {count bound : ℕ} (hCount : count ≤ bound)
    (Ω : Matrix S S ℂ) (hΩ : Ω.PosSemidef)
    (K : Labels x z → Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × S) ℂ)
    (hCols : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (equator : Fin x ↪ Vertices plans) (comp : Fin z ↪ Vertices plans)
    (selected : A ↪ Rows plans) :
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
    ∀ (angles : Outcome bell → MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 e)
      (decoded : Outcome bell → ∀ j, NativeMeasuredWord (m j))
      (b : Outcome bell → MBQCOriginalCopyChoices (fun _ => Bool) 0 e)
      (ψ : Outcome bell → MBQCOriginalRosterBasis plans (Unused plans r S) 0 → ℂ)
      (τ : Outcome bell → Rows plans → ZMod 4),
    let Ξ := liveReference (Qubits (r*r-mbqcPlanVertices plans)) (if conjugate then Ω.map star else Ω)
    let source a w := responseKraus bell ((rspVerifierTagMessage r log).take cap) a *
      protocolNativeGraphSourceEntryCipher plans hSize conjugate q count bound (K w)
    let side a := mbqcOriginalRosterSourceFourierSide equator comp (source a) (ψ a)
    let G a ν := mbqcOriginalPreparationSelectedOperator P plans cap start hCols mode (angles a) (decoded a)
      (b a) (side a ν) selected (τ a)
    (∑ a : Outcome bell, if rspTagReplyAccepted r log ((reply bell a).take cap) then
      ∑ ν : Labels x z, ∑ p : mbqcOriginalCoherentCipherHistory R m 0 e,
        ∑ tail : Path P (start+e) (mbqcOriginalTerminalSizes plans).sum,
          ∑ d : U → Bool, refMass (liveReference (A → Bool) Ξ) (G a ν p tail d)
      else 0) ≤
      (Fintype.card (Labels x z) : ℝ)⁻¹ * ∑ w, refMass (liveReference (RSPTagVertex r → Bool) Ω) (K w) := by
  intro bell start e step D m R U _ _ angles decoded b ψ τ Ξ source side G
  let passed (a : Outcome bell) := rspTagReplyAccepted r log ((reply bell a).take cap)
  let c := (Fintype.card (Labels x z) : ℝ)⁻¹
  let mass a w := refMass (liveReference (Live plans) Ξ) (source a w)
  have hEach (a : Outcome bell) :
      (∑ ν : Labels x z, ∑ p : mbqcOriginalCoherentCipherHistory R m 0 e,
        ∑ tail : Path P (start+e) (mbqcOriginalTerminalSizes plans).sum,
          ∑ d : U → Bool, refMass (liveReference (A → Bool) Ξ) (G a ν p tail d)) =
       c * ∑ w, mass a w :=
    mbqcOriginalPreparationSelectedOperator_sourceReference P plans cap start hCols mode (angles a) (decoded a)
      (b a) equator comp (source a) (ψ a) selected (τ a) Ξ
  have hSwap : (∑ a, if passed a then c * ∑ w, mass a w else 0) =
      c * ∑ w : Labels x z, ∑ a, if passed a then mass a w else 0 := by
    rw [Finset.sum_comm (f := fun w a => if passed a then mass a w else 0),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    cases passed a <;> simp [Finset.mul_sum]
  simp only [hEach]
  rw [hSwap]
  apply mul_le_mul_of_nonneg_left _ (by unfold c; positivity)
  exact Finset.sum_le_sum fun w _ =>
    protocolNativeGraphSourceEntryCipher_bell_reference plans hSize bell cap log conjugate q hCount Ω hΩ (K w)

end

end QSampVerif.HNTest.NativeMeasurement
