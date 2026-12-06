import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphFrameMass

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14300
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel Distillation RSPMBQCSharedReplay CCZInjection
open NativeLabel.MarkedSourcePrepass
open scoped Matrix Classical ComplexOrder

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Vertices (p : List MBQCCopyPlan) := Σ i : Fin p.length, MBQCOriginalRosterVertex p 0 i
private abbrev Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev Workspace (n r : ℕ) := Qubits n × (RSPTagVertex r × Fin 8 → Bool)
private abbrev Ref (p : List MBQCCopyPlan) (n r : ℕ) := Qubits (r*r-mbqcPlanVertices p) × Workspace n r
private abbrev Source (n r : ℕ) := Matrix (Qubits n) ((RSPTagVertex r → Bool) × Workspace n r) ℂ
private abbrev Live (p : List MBQCCopyPlan) := ∀ i : Fin p.length, MBQCOriginalRosterCopyWords p 0 i

/-- The incoming Bell-cut reference used by the centered paired
readout has the exact per-frame first-axis budget on the same
original source chart. The identity keeps all terminal refinements. -/
theorem protocolNativeGraphRecordedFrame_incomingReference {Raw : Type*} [Fintype Raw] {e z : ℕ}
    {S : QFHEScheme} {κ L r : ℕ} [NeZero r] {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (P : Prover) (plans : List MBQCCopyPlan) (hSize : mbqcPlanVertices plans ≤ r*r) (bellRound cap graphCap : ℕ)
    (log : RSPAttemptLog) (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4) {count bound : ℕ} (hCount : count ≤ bound)
    (X : NativeSourceOrientationHistory S κ L P.n r I) (marks : Finset (RSPTagVertex r))
    (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (ψ₀ : QState P.n) (hNorm : bornWeight ψ₀ = 1) (hInput : X.input = amplitudeDensity ψ₀)
    (K : Labels e z → Raw → Source P.n r) (allow : Labels e z → Prop)
    (hCols : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (equator : Fin e ↪ Vertices plans) (comp : Fin z ↪ Vertices plans)
    (modes : List RSPComputationMode) (cipher : (Fin (mbqcPlanVertices plans) → Axis) → Raw → Source P.n r)
    (guard : MBQCOriginalRosterKeys plans 0 → Prop) [DecidablePred guard]
    (hAllow : ∀ book, allow (mbqcOriginalRosterSourceDescriptions equator comp book) ↔ guard book)
    (hK : ∀ book i, K (mbqcOriginalRosterSourceDescriptions equator comp book) i = if guard book then cipher (fun j =>
      (nativeSourceComputationKeyAxisReply (decide (modes.getD j.val .computational = .computational))
        (mbqcOriginalRosterInputKeysEquiv plans book j)).1) i else 0) :
    let m := mbqcPlanVertices plans
    let addr := nativeSourceGraphPrefixAddresses hSize
    let active := Finset.univ.filter (fun j : Fin m => addr (.inl j) ∈ marks)
    let unused := Finset.univ.filter (fun j : Fin (r*r-m) => addr (.inr j) ∈ marks)
    let U := {j : Fin (r*r-m) // j ∉ unused} → Bool
    let orbit := if conjugate then X.graphBankOrientation marks true else X.orientation marks
    let Ω := X.computationReferenceAux marks tags
    let bell := P.steps[bellRound]?
    let start := bellRound+1
    let steps := mbqcPlanEdgeRounds plans
    let _ : DecidableEq (Workspace P.n r) := Classical.decEq _
    let graph := mbqcOriginalRosterCuts plans (Ref plans P.n r) graphCap (fun i => plans[i].choice.mode)
      (fun j => nativePacketProverStep P (start+j))
    let Angles := MBQCOriginalCopyChoices (fun j => (graph j).Angle) 0 steps
    let Phase := Rows plans → ZMod 4
    ∀ (answer : ↥unused → Bool) (ψ : Qubits m → ℂ)
      (multiplicity : ℝ), 0 ≤ multiplicity →
    let weight := multiplicity * (2 : ℝ)^active.card
    let E := mbqcOriginalRosterInputEquiv plans (Ref plans P.n r)
    let η (u : U) := nativeSourceGraphSpectatorKet hSize marks orbit
      (nativeSourceGraphSpectatorLabelCompletion hSize (X.graphLabels marks tags)
        (nativeSourceComputationMarkedAnswers unused answer u)) ψ₀
    let spectator (u : U) := if conjugate then star (η u) else η u
    let clear (u : U) (x : MBQCOriginalRosterBasis plans (Ref plans P.n r) 0) :=
      ψ (E x).1 * Matrix.replicateCol Unit (spectator u) (E x).2 ()
    let left (a : Outcome bell) (i : Raw) (label : Labels e z) := if allow label then
      responseKraus bell ((rspVerifierTagMessage r log).take cap) a *
        protocolNativeGraphSourceEntryCipher plans hSize conjugate pauli count bound (K label i) else 0
    let side u a i := mbqcOriginalRosterSourceFourierSide equator comp (left a i) (clear u)
    let pass (a : Outcome bell) := rspTagReplyAccepted r log ((reply bell a).take cap) = true
    let incoming (u : U) (a : Outcome bell) (i : Raw) (ν : Labels e z) :=
      refMass (liveReference (Live plans) (amplitudeDensity (spectator u))) (side u a i ν).cipher
    (∑ ν : Labels e z, graphRecordedFrameMean weight pass (fun u a i (_ : Angles) (_ : Phase) => incoming u a i ν)) ≤
      (2 : ℝ)^marks.card * (multiplicity * ((Fintype.card (Fin m → Qubits 2) : ℝ)⁻¹ *
        ∑ axis : Fin m → Qubits 2, ∑ i : Raw, refMass (liveReference (RSPTagVertex r → Bool) Ω)
          (cipher (fun j => (modes.getD j.val .computational).axis (bitsEquivFin 2 (axis j))) i))) := by
  intro m addr active unused U orbit Ω bell start steps inst graph Angles Phase answer ψ multiplicity hMult
    weight E η spectator clear left side pass incoming
  let _ : DecidableEq (Workspace P.n r) := inst
  let frame := MBQCOriginalCopyChoices.ofFunction (fun _ => false) 0 steps
  let table := MBQCOriginalCopyChoices.table (fun _ => false) 0 steps frame
  let record (angles : Angles) (τ : Phase) := MBQCOriginalRankedGraphRecord.ofPublicTapes (P := P) (plans := plans)
    (S := Ref plans P.n r) (cap := graphCap) (start := start) angles τ table
  let terminal (u : U) (a : Outcome bell) (i : Raw) (ν : Labels e z) (angles : Angles) (τ : Phase) :=
    ∑ edge : Path P start steps, ∑ q : FutureUseMasks (fun j => (graph j).width) 0 steps,
      ∑ tail : Path P (start+steps) (mbqcOriginalTerminalSizes plans).sum,
        let r := MBQCOriginalRankedGraphRecord.ofLiteralPath (P := P) (p := plans)
          (S := Ref plans P.n r) (cap := graphCap) edge tail angles τ (fun _ => false) q
        (r.withFrameTape frame).referenceMass hCols (side u a i ν) (amplitudeDensity (spectator u))
  have hEqual (ν : Labels e z) :
      graphRecordedFrameMean weight pass (fun u a i (_ : Angles) (_ : Phase) => incoming u a i ν) =
        graphRecordedFrameMean weight pass (fun u a i angles τ => terminal u a i ν angles τ) := by
    have h := originalGraphRecordedFrameMean_reference record hCols (fun u a i => side u a i ν) spectator weight pass
    refine h.trans (congrArg (graphRecordedFrameMean weight pass) ?_)
    funext u a i angles τ
    refine Finset.sum_congr rfl fun edge _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun tail _ => ?_
    exact congrArg (fun r : MBQCOriginalRankedGraphRecord P plans (Ref plans P.n r) graphCap start =>
      r.referenceMass hCols (side u a i ν) (amplitudeDensity (spectator u)))
      (MBQCOriginalRankedGraphRecord.ofPublicTapes_onPath (P := P) (plans := plans) (S := Ref plans P.n r)
        (cap := graphCap) (start := start) edge tail angles τ frame q)
  simp only [hEqual]
  rw [graphRecordedFrameMean_sumLetters]
  simp only [smul_eq_mul]
  exact protocolNativeGraphRecordedFrame_cellReference P plans hSize bellRound cap graphCap log conjugate pauli
    hCount X marks tags ψ₀ hNorm hInput K allow hCols equator comp modes cipher guard hAllow hK frame answer ψ multiplicity hMult

end QSampVerif.HNTest.NativeMeasurement
