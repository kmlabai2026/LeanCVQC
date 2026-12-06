import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedTraceReference
import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourcePhysicalReference

set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 14200
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel Distillation RSPMBQCSharedReplay CCZInjection
open NativeLabel.MarkedSourcePrepass
open scoped Matrix Classical ComplexOrder

private abbrev Live (p : List MBQCCopyPlan) := ∀ i : Fin p.length, MBQCOriginalRosterCopyWords p 0 i
private abbrev Vertices (p : List MBQCCopyPlan) := Σ i : Fin p.length, MBQCOriginalRosterVertex p 0 i
private abbrev Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev Workspace (n r : ℕ) := Qubits n × (RSPTagVertex r × Fin 8 → Bool)
private abbrev Unused (p : List MBQCCopyPlan) (n r : ℕ) := Qubits (r*r-mbqcPlanVertices p) × Workspace n r

/-- The exact recorded graph reference at fixed public angles,
correction and charged frame is controlled by the original Bell
and independent first-axis coins. Marked unused replies may be fixed
as recorded, with their cost included together with the active marks. -/
theorem protocolNativeGraphRecordedFrame_physicalAxisReference {e z : ℕ}
    {S : QFHEScheme} {κ L r : ℕ} [NeZero r] {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (P : Prover) (plans : List MBQCCopyPlan) (hSize : mbqcPlanVertices plans ≤ r*r) (bellRound cap graphCap : ℕ)
    (log : RSPAttemptLog) (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4) {count bound : ℕ} (hCount : count ≤ bound)
    (X : NativeSourceOrientationHistory S κ L P.n r I) (marks : Finset (RSPTagVertex r))
    (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (ψ₀ : QState P.n) (hNorm : bornWeight ψ₀ = 1) (hInput : X.input = amplitudeDensity ψ₀)
    (K : Labels e z → Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × Workspace P.n r) ℂ)
    (hCols : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (equator : Fin e ↪ Vertices plans) (comp : Fin z ↪ Vertices plans)
    (sourceMode : Fin (mbqcPlanVertices plans) → Bool)
    (cipher : (Fin (mbqcPlanVertices plans) → Axis) → Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × Workspace P.n r) ℂ)
    (guard : MBQCOriginalRosterKeys plans 0 → Prop) [DecidablePred guard]
    (hK : ∀ book, K (mbqcOriginalRosterSourceDescriptions equator comp book) = if guard book then cipher (fun j =>
      (nativeSourceComputationKeyAxisReply (sourceMode j) (mbqcOriginalRosterInputKeysEquiv plans book j)).1) else 0) :
    let m := mbqcPlanVertices plans
    let W := Qubits (r*r-m)
    let addr := nativeSourceGraphPrefixAddresses hSize
    let active := Finset.univ.filter (fun j : Fin m => addr (.inl j) ∈ marks)
    let unused := Finset.univ.filter (fun j : Fin (r*r-m) => addr (.inr j) ∈ marks)
    let Free := {j : Fin (r*r-m) // j ∉ unused} → Bool
    let s := if conjugate then X.graphBankOrientation marks true else X.orientation marks
    let spectator (w : W) := amplitudeDensity (nativeSourceGraphSpectatorKet hSize marks s
      (nativeSourceGraphSpectatorLabelCompletion hSize (X.graphLabels marks tags) w) ψ₀)
    let Ω := X.computationReferenceAux marks tags
    let bell := P.steps[bellRound]?
    let start := bellRound+1
    let _ : DecidableEq (Workspace P.n r) := Classical.decEq _
    ∀ (template : W → Outcome bell → Labels e z → MBQCOriginalRankedGraphRecord P plans (Unused plans P.n r) graphCap start)
      (ψ : W → Outcome bell → MBQCOriginalRosterBasis plans (Unused plans P.n r) 0 → ℂ)
      (answer : ↥unused → Bool),
    let Ξ (w : W) := if conjugate then (spectator w).map star else spectator w
    let source a label := responseKraus bell ((rspVerifierTagMessage r log).take cap) a *
      protocolNativeGraphSourceEntryCipher plans hSize conjugate pauli count bound (K label)
    let side w a := mbqcOriginalRosterSourceFourierSide equator comp (source a) (ψ w a)
    let mass (w : W) := ∑ a : Outcome bell, if rspTagReplyAccepted r log ((reply bell a).take cap) then
      ∑ ν : Labels e z,
        let record := template w a ν
        ∑ edge : Path P start record.count, ∑ q : FutureUseMasks record.width 0 record.count, ∑ terminal : record.Tail,
          (record.onPath edge q terminal).referenceMass hCols (side w a ν) (Ξ w)
      else 0
    (2 : ℝ)^active.card * ((Fintype.card Free : ℝ)⁻¹ * ∑ w : Free,
      mass (nativeSourceComputationMarkedAnswers unused answer w)) ≤
    (2 : ℝ)^marks.card * ((Fintype.card (Fin m → Qubits 2) : ℝ)⁻¹ * ∑ axis : Fin m → Qubits 2,
      refMass (liveReference (RSPTagVertex r → Bool) Ω) (cipher (fun j =>
        (if sourceMode j then RSPComputationMode.computational else .equatorial).axis (bitsEquivFin 2 (axis j))))) := by
  intro m W addr active unused Free s spectator Ω bell start _ template ψ answer Ξ source side mass
  let passed (a : Outcome bell) := rspTagReplyAccepted r log ((reply bell a).take cap)
  let value (w : W) (a : Outcome bell) (d : Labels e z) := refMass (liveReference (Live plans) (Ξ w)) (source a d)
  let weight := (Fintype.card (Labels e z) : ℝ)⁻¹
  have hEach (w : W) (a : Outcome bell) :
      (∑ ν : Labels e z,
        let record := template w a ν
        ∑ edge : Path P start record.count, ∑ q : FutureUseMasks record.width 0 record.count, ∑ terminal : record.Tail,
          (record.onPath edge q terminal).referenceMass hCols (side w a ν) (Ξ w)) =
      weight * ∑ d : Labels e z, value w a d := by
    calc
      _ = ∑ ν : Labels e z, refMass (liveReference (Live plans) (Ξ w)) (side w a ν).cipher :=
        Finset.sum_congr rfl fun ν _ => (template w a ν).referenceMass_complete_paths hCols (side w a ν) (Ξ w)
      _ = _ := mbqcOriginalRosterSourceFourierStart_reference equator comp (source a) (ψ w a)
        (liveReference (Live plans) (Ξ w))
  have hMass (w : W) : mass w = ∑ a : Outcome bell, if passed a then weight * ∑ d : Labels e z, value w a d else 0 := by
    unfold mass
    exact Finset.sum_congr rfl fun a _ => if_congr (Iff.refl (passed a = true)) (hEach w a) rfl
  have hPos (w : W) : (Ξ w).PosSemidef := by
    have hSpec : (spectator w).PosSemidef := Matrix.posSemidef_vecMulVec_self_star _
    cases h : conjugate
    · simpa only [Ξ,h,if_false,Bool.false_eq_true] using hSpec
    · have hStar : (spectator w).map star = (spectator w)ᵀ := by
        ext i j
        exact congrArg (fun M : Matrix (Unused plans P.n r) (Unused plans P.n r) ℂ => M j i) hSpec.1.eq
      simpa only [Ξ,h,if_true,hStar] using hSpec.transpose
  have hMassNonneg (w : W) : 0 ≤ mass w := by
    rw [hMass]
    refine Finset.sum_nonneg fun a _ => ?_
    split
    · refine mul_nonneg (by unfold weight; positivity) (Finset.sum_nonneg fun d _ => ?_)
      exact (RCLike.nonneg_iff.mp
        (((liveReference_pos (L := Live plans) _ (hPos w)).mul_mul_conjTranspose_same (source a d)).trace_nonneg)).1
    · exact le_rfl
  have hΩ : Ω.PosSemidef := X.graphSpectatorWorkspace_pos marks tags ψ₀ hInput
  have hMean := X.graphSpectatorReference_average hSize marks tags conjugate ψ₀ hNorm hInput
  let val (w : W) (a : Outcome bell) (d : Labels e z) := if passed a then value w a d else 0
  have hPull (w : W) (a : Outcome bell) :
      (if passed a then weight * ∑ d : Labels e z, value w a d else 0) =
      weight * ∑ d : Labels e z, val w a d := by
    by_cases h : passed a = true <;> simp [h,val]
  let denom := (Fintype.card W : ℝ)⁻¹
  have hTotal : denom * (∑ w : W, mass w) ≤
      weight * ∑ d : Labels e z, refMass (liveReference (RSPTagVertex r → Bool) Ω) (K d) := by
    simp only [hMass,hPull,← Finset.mul_sum]
    have hReorder : (∑ w : W, ∑ a : Outcome bell, ∑ d : Labels e z, val w a d) =
        ∑ d : Labels e z, ∑ w : W, ∑ a : Outcome bell, val w a d := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Outcome bell))) (t := Finset.univ (α := Labels e z))]
      exact Finset.sum_comm
    rw [hReorder,← mul_assoc,mul_comm denom weight,mul_assoc,Finset.mul_sum (s := Finset.univ) (a := denom)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => ?_) (by unfold weight; positivity)
    exact protocolNativeGraphSourceEntryCipher_bell_spectatorMean plans hSize bell cap log
      conjugate pauli hCount Ω hΩ (K d) spectator hMean
  have hAxis := hTotal.trans (mbqcOriginalRosterSourceDescriptions_axisReference equator comp sourceMode
    (liveReference (RSPTagVertex r → Bool) Ω) (liveReference_pos Ω hΩ) cipher guard K hK)
  exact nativeSourceGraphReference_markedUnused_le hSize marks mass hMassNonneg _ hAxis answer

end QSampVerif.HNTest.NativeMeasurement
