import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphPackedFrameMean

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel MBQCPadWord Distillation
open scoped Classical Matrix

noncomputable section

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Inputs (p : List MBQCCopyPlan) := Σ i : Fin p.length, MBQCOriginalRosterVertex p 0 i
private abbrev Words (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ
private abbrev Ref (r m : ℕ) (S : Type*) := Qubits (r*r-m) × S
private abbrev Frames {p : List MBQCCopyPlan} {e : ℕ} (charged : Fin e ↪ Inputs p) :=
  MBQCOriginalFourierChoice (fun j : Fin (mbqcPlanEdgeRounds p) => decide (j.val ∈ mbqcOriginalMarkedFrameClocks charged))
private abbrev Angles (P : Prover) (p : List MBQCCopyPlan) (R : Type*) [Fintype R] [DecidableEq R] (cap start : ℕ) :=
  MBQCOriginalCopyChoices (fun j => (mbqcOriginalRosterCuts p R cap (fun i => p[i].choice.mode)
    (fun k => nativePacketProverStep P (start+k)) j).Angle) 0 (mbqcPlanEdgeRounds p)

/-- The literal original graph readout equals the frame mean of the
same certified paired physical cells used to bound the original rank
law. Each cell keeps its actual observation on the full raw path. -/
theorem protocolNativeGraphOriginalRecordedOutput_selectedCells {U A O S I F L : Type*}
    [Fintype U] [Fintype A] [Fintype S] [DecidableEq S] [Fintype I] [Fintype F] [Fintype L] {e z m : ℕ}
    (front : ClassicalVerifier) (P : Prover) (x : Str) (stop cap r : ℕ) [NeZero r]
    {p q : List MBQCCopyPlan} (geometry : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hq : m = mbqcPlanVertices q) (hCols : ∀ i : Fin q.length, 0 < q[i].shape.columns)
    (priorLog : RSPAttemptLog) (ψ : Qubits (mbqcPlanVertices q) → ℂ) (spectator : U → Ref r (mbqcPlanVertices q) S → ℂ)
    (equator : Fin e ↪ Inputs q) (comp : Fin z ↪ Inputs q)
    (K H : Words e z → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis q (Ref r (mbqcPlanVertices q) S) 0) ℂ)
    (selected : A ↪ Rows q) (allowL allowR : Words e z → Prop)
    (observe : Outcome P.steps[stop]? → Path P (stop+1) (mbqcPlanEdgeRounds q) →
      Path P (stop+1+mbqcPlanEdgeRounds q) (mbqcOriginalTerminalSizes q).sum →
        (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ)) (scale : ℝ)
    (frame : F ≃ Frames equator) (letterL letterR : L ≃ Words e z) (table : F → ℕ → Bool)
    (hTable : ∀ f, MBQCOriginalCopyChoices.table (fun _ => false) 0 (mbqcPlanEdgeRounds q)
      (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 (mbqcPlanEdgeRounds q) (frame f).val) = table f)
    (pass : Outcome P.steps[stop]? → Prop)
    (hPass : ∀ a, rspTagReplyAccepted r priorLog ((reply P.steps[stop]? a).take cap) = true ↔ pass a) :
    let bell := P.steps[stop]?
    let msg := (rspVerifierTagMessage r priorLog).take cap
    let start := stop+1
    let sense := front.msgBound x
    let R := Ref r m S
    let Rq := Ref r (mbqcPlanVertices q) S
    let E := mbqcOriginalRosterInputEquiv q Rq
    let clear (u : U) (v : MBQCOriginalRosterBasis q Rq 0) := ψ (E v).1 * spectator u (E v).2
    let sideL (u : U) (a : Outcome bell) (i : I) (l : L) :=
      mbqcOriginalRosterSourceFourierSide equator comp
        (fun ν => if allowL ν then responseKraus bell msg a * K ν i else 0) (clear u) (letterL l)
    let sideR (u : U) (a : Outcome bell) (i : I) (l : L) :=
      mbqcOriginalRosterSourceFourierSide equator comp
        (fun ν => if allowR ν then responseKraus bell msg a * H ν i else 0) (clear u) (letterR l)
    let master (angles : Angles P p R sense start) (τ : Rows p → ZMod 4) :=
      MBQCOriginalRankedGraphRecord.forPublicTapes (P := P) (p := p) (S := R) (cap := sense) (start := start) angles τ
    ∀ (base : MBQCOriginalRankedGraphRecord P p R sense start)
      (cell : U → Outcome bell → I → ∀ (angles : Angles P p R sense start) (τ : Rows p → ZMod 4),
        F × L → F × L → OriginalRankedGraphPairCell (master angles τ) A O q),
    let place := Equiv.cast (congrArg (fun k => MBQCOriginalRosterCoherentSide P.n q (Ref r k S) 0) hq)
    (∀ u a i θ τ f g, pass a →
      let pair := cell u a i θ τ f g
      pair.active = true ∧ pair.selected = selected ∧
        place pair.left = sideL u a i f.2 ∧ place pair.right = sideR u a i g.2 ∧
        ∀ raw : (master θ τ).LiteralPhysicalPath,
          let moved := (master θ τ).literalPhysicalPathEquiv geometry raw
          pair.observe raw = observe a moved.1 moved.2.2) →
    (scale • ((Fintype.card U : ℝ)⁻¹ • ∑ u : U,
      protocolNativeGraphOriginalRecordedOutput front P x stop cap r q hCols priorLog E ψ ψ
        (Matrix.replicateCol Unit (spectator u)) (1 : Matrix Rq Rq ℂ)
        equator comp equator comp K H selected allowL allowR observe)) =
      ∑ f : F × L, ∑ g : F × L, graphRecordedFrameMean scale pass fun u a i θ τ =>
        ∑ path : base.LiteralPhysicalPath, (cell u a i θ τ f g).output (table f.1) (table g.1) (1 : Matrix R R ℂ) path := by
  intro bell msg start sense R Rq E clear sideL sideR master base cell place hCell
  let left (u : U) (a : Outcome bell) (i : I) (l : L) := place.symm (sideL u a i l)
  let right (u : U) (a : Outcome bell) (i : I) (l : L) := place.symm (sideR u a i l)
  have result := protocolNativeGraphOriginalRecordedOutput_commonPairMeans front P x stop cap r geometry hq hCols priorLog
    ψ spectator equator comp K H selected allowL allowR observe scale frame letterL letterR table hTable pass hPass
    base left right (fun u a i l _ => place.apply_symm_apply (sideL u a i l))
    (fun u a i l _ => place.apply_symm_apply (sideR u a i l))
  refine result.trans ?_
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  apply graphRecordedFrameMean_congr
  intro u a i θ τ ha
  let reader (raw : (master θ τ).LiteralPhysicalPath) :=
    let moved := (master θ τ).literalPhysicalPathEquiv geometry raw
    observe a moved.1 moved.2.2
  let original : OriginalRankedGraphPairCell (master θ τ) A O q :=
    ⟨geometry,left u a i f.2,right u a i g.2,selected,hCols,true,reader⟩
  let chosen := cell u a i θ τ f g
  obtain ⟨hActive,hSelected,hLeft,hRight,hObserver⟩ := hCell u a i θ τ f g ha
  have hL : chosen.left = original.left := place.injective (hLeft.trans (place.apply_symm_apply _).symm)
  have hR : chosen.right = original.right := place.injective (hRight.trans (place.apply_symm_apply _).symm)
  have hObs : chosen.observe = original.observe := funext hObserver
  have ext (C D : OriginalRankedGraphPairCell (master θ τ) A O q)
      (hl : C.left = D.left) (hr : C.right = D.right) (hs : C.selected = D.selected)
      (ha : C.active = D.active) (ho : C.observe = D.observe) : C = D := by
    cases C
    cases D
    congr
  have hExact : chosen = original := ext chosen original hL hR hSelected hActive hObs
  exact Finset.sum_congr rfl fun path _ =>
    congrArg (fun c : OriginalRankedGraphPairCell (master θ τ) A O q =>
      c.output (table f.1) (table g.1) (1 : Matrix R R ℂ) path) hExact.symm

end

end QSampVerif.HNTest.NativeMeasurement
