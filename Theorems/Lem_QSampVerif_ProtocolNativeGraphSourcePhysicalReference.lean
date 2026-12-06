import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceAxisReference
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourceSpectatorReference

set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 14000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel Distillation RSPMBQCSharedReplay CCZInjection
open NativeLabel.MarkedSourcePrepass
open scoped Matrix Classical ComplexOrder

private abbrev Rows (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, Fin plans[i].shape.rows
private abbrev Vertices (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, MBQCOriginalRosterVertex plans 0 i
private abbrev Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev Workspace (n r : ℕ) := Qubits n × (RSPTagVertex r × Fin 8 → Bool)
private abbrev Unused (plans : List MBQCCopyPlan) (n r : ℕ) := Qubits (r*r-mbqcPlanVertices plans) × Workspace n r

/-- For an actual physical source orientation, the guarded graph
reference and the matching unused marked replies cost at most one
factor of two per marked source site. The remaining budget is the
original unrestricted physical first-axis mean before Bell. -/
theorem protocolNativeGraphSourceFourier_physicalAxisReference {A : Type*} [Fintype A] {e z : ℕ}
    {S : QFHEScheme} {κ L r : ℕ} [NeZero r] {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (P : Prover) (plans : List MBQCCopyPlan) (hSize : mbqcPlanVertices plans ≤ r*r) (bellRound cap : ℕ)
    (log : RSPAttemptLog) (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4) {count bound : ℕ} (hCount : count ≤ bound)
    (X : NativeSourceOrientationHistory S κ L P.n r I) (marks : Finset (RSPTagVertex r))
    (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (ψ₀ : QState P.n) (hNorm : bornWeight ψ₀ = 1) (hInput : X.input = amplitudeDensity ψ₀)
    (K : Labels e z → Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × Workspace P.n r) ℂ)
    (hCols : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (equator : Fin e ↪ Vertices plans) (comp : Fin z ↪ Vertices plans) (selected : A ↪ Rows plans)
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
    let countEdge := mbqcPlanEdgeRounds plans
    let step (j : ℕ) := nativePacketProverStep P (start+j)
    let _ : DecidableEq (Workspace P.n r) := Classical.decEq _
    let D := mbqcOriginalRosterCuts plans (Unused plans P.n r) cap mode step
    let width (j : ℕ) := (D j).width
    let R (j : ℕ) := Qubits (step j).outW.length
    let U := {i : Rows plans // i ∉ Set.range selected}
    let _ : DecidableEq U := Classical.decEq _
    let _ : Fintype U := Fintype.ofFinite _
    ∀ (angles : W → Outcome bell → MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 countEdge)
      (decoded : W → Outcome bell → ∀ j, NativeMeasuredWord (width j))
      (b : W → Outcome bell → MBQCOriginalCopyChoices (fun _ => Bool) 0 countEdge)
      (ψ : W → Outcome bell → MBQCOriginalRosterBasis plans (Unused plans P.n r) 0 → ℂ)
      (τ : W → Outcome bell → Rows plans → ZMod 4)
      (answer : ↥unused → Bool),
    let Ξ (w : W) := if conjugate then (spectator w).map star else spectator w
    let source a label := responseKraus bell ((rspVerifierTagMessage r log).take cap) a *
      protocolNativeGraphSourceEntryCipher plans hSize conjugate pauli count bound (K label)
    let side w a := mbqcOriginalRosterSourceFourierSide equator comp (source a) (ψ w a)
    let G w a ν := mbqcOriginalPreparationSelectedOperator P plans cap start hCols mode (angles w a) (decoded w a)
      (b w a) (side w a ν) selected (τ w a)
    let mass (w : W) := ∑ a : Outcome bell, if rspTagReplyAccepted r log ((reply bell a).take cap) then
      ∑ ν : Labels e z, ∑ p : mbqcOriginalCoherentCipherHistory R width 0 countEdge,
        ∑ tail : Path P (start+countEdge) (mbqcOriginalTerminalSizes plans).sum,
          ∑ d : U → Bool, refMass (liveReference (A → Bool) (Ξ w)) (G w a ν p tail d)
      else 0
    (2 : ℝ)^active.card * ((Fintype.card Free : ℝ)⁻¹ * ∑ w : Free,
      mass (nativeSourceComputationMarkedAnswers unused answer w)) ≤
    (2 : ℝ)^marks.card * ((Fintype.card (Fin m → Qubits 2) : ℝ)⁻¹ * ∑ axis : Fin m → Qubits 2,
      refMass (liveReference (RSPTagVertex r → Bool) Ω) (cipher (fun j =>
        (if sourceMode j then RSPComputationMode.computational else .equatorial).axis (bitsEquivFin 2 (axis j))))) := by
  intro m W addr active unused Free s spectator Ω bell start countEdge step _ D width R U _ _ angles decoded b ψ τ answer
    Ξ source side G mass
  have hΩ : Ω.PosSemidef := X.graphSpectatorWorkspace_pos marks tags ψ₀ hInput
  have hMean := X.graphSpectatorReference_average hSize marks tags conjugate ψ₀ hNorm hInput
  have hNonnegative (w : W) : 0 ≤ mass w := by
    have hSpec : (spectator w).PosSemidef :=
      Matrix.posSemidef_vecMulVec_self_star _
    have hXi : (Ξ w).PosSemidef := by
      by_cases hB : conjugate = true
      · have hStar : (spectator w).map star = (spectator w)ᵀ := by
          ext i j
          exact congrArg (fun M : Matrix (Unused plans P.n r) (Unused plans P.n r) ℂ => M j i) hSpec.1.eq
        simpa only [Ξ,if_pos hB,hStar] using hSpec.transpose
      · simpa only [Ξ,if_neg hB] using hSpec
    have hRef := QSampVerif.Distillation.liveReference_pos (L := A → Bool) _ hXi
    unfold mass
    refine Finset.sum_nonneg fun a _ => ?_
    split
    · exact Finset.sum_nonneg fun ν _ => Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun tail _ =>
        Finset.sum_nonneg fun d _ => (RCLike.nonneg_iff.mp ((hRef.mul_mul_conjTranspose_same (G w a ν p tail d)).trace_nonneg)).1
    · exact le_rfl
  have hBase := protocolNativeGraphSourceFourier_axisReference (A := A) (I := W) (S := Workspace P.n r)
    (x := e) (z := z) P plans hSize bellRound cap log conjugate pauli hCount Ω hΩ spectator hMean
  have hCoeff := hBase K hCols mode equator comp selected sourceMode cipher guard hK
  have hFrame := hCoeff angles
  have hDecode := hFrame decoded
  have hAxis := hDecode b ψ τ
  exact nativeSourceGraphReference_markedUnused_le hSize marks mass hNonnegative _ hAxis answer

end QSampVerif.HNTest.NativeMeasurement
