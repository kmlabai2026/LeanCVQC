import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedReferenceInput

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 15400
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

private theorem mean_le_const {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) (q : ℝ)
    (h : ∀ a, f a ≤ q) : (Fintype.card A : ℝ)⁻¹ * (∑ a, f a) ≤ q := by
  have hCard : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  calc
    _ ≤ (Fintype.card A : ℝ)⁻¹ * (∑ _ : A, q) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => h a) (inv_nonneg.mpr hCard.le)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hCard.ne',one_mul]

private theorem orientedDensity {A : Type*} (b : Bool) (u : A → ℂ) :
    amplitudeDensity (if b then star u else u) = if b then (amplitudeDensity u).map star else amplitudeDensity u := by
  cases b
  · rfl
  · ext i j
    simp only [if_true,amplitudeDensity,Matrix.map_apply,Matrix.vecMulVec_apply,star_mul,star_star,Pi.star_apply]
    exact mul_comm _ _

/-- The original positive reference of one charged frame, summed over
all physical source Kraus records and the literal public angle and
terminal correction means, is bounded by the original first-axis
normalization on the very same physical source rectangles. -/
theorem protocolNativeGraphRecordedFrame_cellReference {Raw : Type*} [Fintype Raw] {e z : ℕ}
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
    ∀ (frame : MBQCOriginalCopyChoices (fun _ => Bool) 0 steps)
      (answer : ↥unused → Bool) (ψ : Qubits m → ℂ)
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
    let reference (u : U) (a : Outcome bell) (i : Raw) (ν : Labels e z) (angles : Angles) (τ : Phase) :=
      ∑ edge : Path P start steps, ∑ q : FutureUseMasks (fun j => (graph j).width) 0 steps,
        ∑ terminal : Path P (start+steps) (mbqcOriginalTerminalSizes plans).sum,
          let record := MBQCOriginalRankedGraphRecord.ofLiteralPath (P := P) (p := plans)
            (S := Ref plans P.n r) (cap := graphCap) edge terminal angles τ (fun _ => false) q
          (record.withFrameTape frame).referenceMass hCols (side u a i ν) (amplitudeDensity (spectator u))
    weight * ((Fintype.card U : ℝ)⁻¹ * ∑ u : U,
      ∑ a : Outcome bell, if rspTagReplyAccepted r log ((reply bell a).take cap) then
        ∑ i : Raw, ∑ ν : Labels e z, (Fintype.card Angles : ℝ)⁻¹ * ∑ angles : Angles,
          (Fintype.card Phase : ℝ)⁻¹ * ∑ τ : Phase, reference u a i ν angles τ
      else 0) ≤
    (2 : ℝ)^marks.card * (multiplicity * ((Fintype.card (Fin m → Qubits 2) : ℝ)⁻¹ *
      ∑ axis : Fin m → Qubits 2, ∑ i : Raw, refMass (liveReference (RSPTagVertex r → Bool) Ω)
        (cipher (fun j => (modes.getD j.val .computational).axis (bitsEquivFin 2 (axis j))) i))) := by
  intro m addr active unused U orbit Ω bell start steps _ graph Angles Phase frame answer ψ multiplicity hMult
    weight E η spectator clear left side reference
  let c := (Fintype.card U : ℝ)⁻¹
  let ac := (2 : ℝ)^active.card
  let markedCost := (2 : ℝ)^marks.card
  let da := (Fintype.card (Fin m → Qubits 2) : ℝ)⁻¹
  let pass (a : Outcome bell) := rspTagReplyAccepted r log ((reply bell a).take cap) = true
  let rhs (axis : Fin m → Qubits 2) (i : Raw) :=
    refMass (liveReference (RSPTagVertex r → Bool) Ω)
      (cipher (fun j => (modes.getD j.val .computational).axis (bitsEquivFin 2 (axis j))) i)
  let sourceMode (j : Fin m) := decide (modes.getD j.val .computational = .computational)
  have hMode (j : Fin m) : (if sourceMode j then .computational else .equatorial : RSPComputationMode) =
      modes.getD j.val .computational := by
    unfold sourceMode
    cases modes.getD j.val .computational <;> simp
  let build (d : Labels e z) (i : Raw) := if allow d then K d i else 0
  have hBuild (i : Raw) (book : MBQCOriginalRosterKeys plans 0) :
      build (mbqcOriginalRosterSourceDescriptions equator comp book) i =
        if guard book then cipher (fun j =>
          (nativeSourceComputationKeyAxisReply (sourceMode j) (mbqcOriginalRosterInputKeysEquiv plans book j)).1) i else 0 := by
    by_cases h : guard book
    · simpa only [build,if_pos ((hAllow book).2 h)] using hK book i
    · simp only [build,if_neg h,if_neg (fun h' => h ((hAllow book).1 h'))]
  have hEntry (a : Outcome bell) (i : Raw) (d : Labels e z) :
      responseKraus bell ((rspVerifierTagMessage r log).take cap) a *
        protocolNativeGraphSourceEntryCipher plans hSize conjugate pauli count bound (build d i) = left a i d := by
    by_cases h : allow d
    · simp only [build,left,if_pos h]
    · simp only [build,left,if_neg h,protocolNativeGraphSourceEntryCipher_zero,Matrix.mul_zero]
  let tape := MBQCOriginalCopyChoices.table (fun _ => false) 0 steps frame
  let moment (u : Qubits (r*r-m)) := nativeSourceGraphSpectatorKet hSize marks orbit
    (nativeSourceGraphSpectatorLabelCompletion hSize (X.graphLabels marks tags) u) ψ₀
  let vec (u : Qubits (r*r-m)) (_ : Outcome bell) (x : MBQCOriginalRosterBasis plans (Ref plans P.n r) 0) :=
    ψ (E x).1 * Matrix.replicateCol Unit (if conjugate then star (moment u) else moment u) (E x).2 ()
  let atTape (i : Raw) (angles : Angles) (τ : Phase) := ac * (c * ∑ u : U,
    ∑ a : Outcome bell, if pass a then ∑ ν : Labels e z, reference u a i ν angles τ else 0)
  have hTape (i : Raw) (angles : Angles) (τ : Phase) :
      atTape i angles τ ≤ markedCost*(da*∑ axis : Fin m → Qubits 2, rhs axis i) := by
    let template (_ : Qubits (r*r-m)) (_ : Outcome bell) (_ : Labels e z) :=
      MBQCOriginalRankedGraphRecord.ofPublicTapes (P := P) (plans := plans) (S := Ref plans P.n r)
        (cap := graphCap) (start := start) angles τ tape
    have hRef := protocolNativeGraphRecordedFrame_physicalAxisReference P plans hSize bellRound cap graphCap log conjugate pauli
      hCount X marks tags ψ₀ hNorm hInput (fun d => build d i) hCols equator comp sourceMode (fun f => cipher f i)
      guard (hBuild i) template vec answer
    simp only [hMode] at hRef
    refine le_trans ?_ hRef
    apply le_of_eq
    apply congrArg (fun f : ℝ => ac*(c*f))
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => ?_
    refine if_congr (Iff.refl (pass a)) ?_ rfl
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun edge _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun terminal _ => ?_
    simp only [template]
    have hRecord : (MBQCOriginalRankedGraphRecord.ofPublicTapes (cap := graphCap) angles τ tape).onPath edge q terminal =
        (MBQCOriginalRankedGraphRecord.ofLiteralPath (cap := graphCap) edge terminal angles τ (fun _ => false) q).withFrameTape frame :=
      MBQCOriginalRankedGraphRecord.ofPublicTapes_onPath (P := P) (plans := plans) (S := Ref plans P.n r)
        (cap := graphCap) (start := start) edge terminal angles τ frame q
    rw [hRecord]
    rw [← orientedDensity]
    have hLeft := funext (hEntry a i)
    rw [hLeft]
  let ca := (Fintype.card Angles : ℝ)⁻¹
  let ct := (Fintype.card Phase : ℝ)⁻¹
  let _ : Nonempty Angles := ⟨MBQCOriginalCopyChoices.ofFunction
    (mbqcOriginalRosterCuts_defaultAngle plans (Ref plans P.n r) graphCap (fun i => plans[i].choice.mode)
      (fun j => nativePacketProverStep P (start+j))) 0 steps⟩
  have hMean (i : Raw) : ca*(∑ angles : Angles, ct*∑ τ : Phase, atTape i angles τ) ≤
      markedCost*(da*∑ axis : Fin m → Qubits 2, rhs axis i) :=
    mean_le_const _ _ (fun angles => mean_le_const _ _ (hTape i angles))
  have hMove :
      ac * (c * ∑ u : U, ∑ a : Outcome bell, if pass a then
        ∑ i : Raw, ∑ ν : Labels e z, ca * ∑ angles : Angles, ct * ∑ τ : Phase, reference u a i ν angles τ else 0) =
      ∑ i : Raw, ca * ∑ angles : Angles, ct * ∑ τ : Phase, atTape i angles τ := by
    have hPass (u : U) (a : Outcome bell) :
        (if pass a then ∑ i : Raw, ∑ ν : Labels e z, ca * ∑ angles : Angles, ct * ∑ τ : Phase, reference u a i ν angles τ else 0) =
        ∑ i : Raw, ∑ ν : Labels e z, ca * ∑ angles : Angles, ct * ∑ τ : Phase,
          if pass a then reference u a i ν angles τ else 0 := by
      by_cases h : pass a <;> simp [h]
    have hPassAt (u : U) (a : Outcome bell) (i : Raw) (angles : Angles) (τ : Phase) :
        (if pass a then ∑ ν : Labels e z, reference u a i ν angles τ else 0) =
        ∑ ν : Labels e z, if pass a then reference u a i ν angles τ else 0 := by
      by_cases h : pass a <;> simp [h]
    simp only [atTape,hPass,hPassAt]
    simp only [Finset.mul_sum]
    have hScale (v : ℝ) : ac*(c*(ca*(ct*v))) = ca*(ct*(ac*(c*v))) := by ring
    simp only [hScale]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Outcome bell)) (t := Finset.univ (α := Raw))]
    rw [Finset.sum_comm (s := Finset.univ (α := U)) (t := Finset.univ (α := Raw))]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Labels e z)) (t := Finset.univ (α := Angles)),
      Finset.sum_comm (s := Finset.univ (α := Outcome bell)) (t := Finset.univ (α := Angles)),
      Finset.sum_comm (s := Finset.univ (α := U)) (t := Finset.univ (α := Angles))]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Labels e z)) (t := Finset.univ (α := Phase)),
      Finset.sum_comm (s := Finset.univ (α := Outcome bell)) (t := Finset.univ (α := Phase)),
      Finset.sum_comm (s := Finset.univ (α := U)) (t := Finset.univ (α := Phase))]
  change ((multiplicity*ac) * (c * ∑ u : U, ∑ a : Outcome bell, if pass a then
    ∑ i : Raw, ∑ ν : Labels e z, ca * ∑ angles : Angles, ct * ∑ τ : Phase, reference u a i ν angles τ else 0)) ≤
    markedCost * (multiplicity * (da * ∑ axis : Fin m → Qubits 2, ∑ i : Raw, rhs axis i))
  rw [mul_assoc,hMove,mul_left_comm markedCost multiplicity]
  apply mul_le_mul_of_nonneg_left _ hMult
  calc
    _ ≤ ∑ i : Raw, markedCost*(da*∑ axis : Fin m → Qubits 2, rhs axis i) :=
      Finset.sum_le_sum fun i _ => hMean i
    _ = _ := by rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_comm (s := Finset.univ (α := Raw))]

end QSampVerif.HNTest.NativeMeasurement
