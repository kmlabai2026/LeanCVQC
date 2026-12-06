import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphPackedPair
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedCommonRows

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

/-- The exact canonical recorded readout over one actual roster is
its guarded common packed graph-pair frame mean. The private active
vertex width and the common width are transported together in the
literal paths and physical source arms. -/
theorem protocolNativeGraphOriginalRecordedOutput_commonPairMeans {U A O S I F L : Type*}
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
    ∀ (base : MBQCOriginalRankedGraphRecord P p R sense start)
      (left right : U → Outcome bell → I → L → MBQCOriginalRosterCoherentSide P.n q R 0),
    let place := cast (congrArg (fun k => MBQCOriginalRosterCoherentSide P.n q (Ref r k S) 0) hq)
    (∀ u a i l, pass a → place (left u a i l) = sideL u a i l) →
    (∀ u a i l, pass a → place (right u a i l) = sideR u a i l) →
    let paired (u : U) (a : Outcome bell) (i : I) (angles : Angles P p R sense start) (τ : Rows p → ZMod 4)
        (f g : F × L) :=
      let master := MBQCOriginalRankedGraphRecord.forPublicTapes (P := P) (p := p) (S := R) (cap := sense) (start := start) angles τ
      let reader (path : master.LiteralPhysicalPath) := let moved := master.literalPhysicalPathEquiv geometry path
        observe a moved.1 moved.2.2
      let cell : OriginalRankedGraphPairCell master A O q := ⟨geometry,left u a i f.2,right u a i g.2,selected,hCols,true,reader⟩
      fun path : base.LiteralPhysicalPath => cell.output (table f.1) (table g.1) (1 : Matrix R R ℂ) path
    (scale • ((Fintype.card U : ℝ)⁻¹ • ∑ u : U,
      protocolNativeGraphOriginalRecordedOutput front P x stop cap r q hCols priorLog E ψ ψ
        (Matrix.replicateCol Unit (spectator u)) (1 : Matrix Rq Rq ℂ)
        equator comp equator comp K H selected allowL allowR observe)) =
      ∑ f : F × L, ∑ g : F × L, graphRecordedFrameMean scale pass fun u a i θ τ =>
        ∑ path : base.LiteralPhysicalPath, paired u a i θ τ f g path := by
  intro bell msg start sense R Rq E clear sideL sideR base left right place hSidesL hSidesR paired
  subst m
  have hRead := protocolNativeGraphOriginalRecordedOutput_commonFrameMeans front P x stop cap r base geometry hCols priorLog
    E ψ ψ (fun u => Matrix.replicateCol Unit (spectator u)) (1 : Matrix Rq Rq ℂ)
    equator comp equator comp K H selected allowL allowR observe scale frame frame letterL letterR table table hTable hTable pass hPass
  refine hRead.trans ?_
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  apply graphRecordedFrameMean_congr
  intro u a i θ τ ha
  refine Finset.sum_congr rfl fun path _ => ?_
  simp only [Fintype.sum_unique]
  let master := MBQCOriginalRankedGraphRecord.forPublicTapes (P := P) (p := p) (S := R) (cap := sense) (start := start) θ τ
  let carried := (master.onPath path.1 path.2.1 path.2.2).transport geometry
  let moved := master.literalPhysicalPathEquiv geometry path
  let evaluation (l r : MBQCOriginalRosterCoherentSide P.n q R 0) := carried.selectedPairedOutput hCols l r
    (MBQCOriginalCopyChoices.ofFunction (table f.1) 0 carried.count)
    (MBQCOriginalCopyChoices.ofFunction (table g.1) 0 carried.count) selected (1 : Matrix R R ℂ) (observe a moved.1 moved.2.2)
  have hl : left u a i f.2 = sideL u a i f.2 := hSidesL u a i f.2 ha
  have hr : right u a i g.2 = sideR u a i g.2 := hSidesR u a i g.2 ha
  exact (congrArg₂ evaluation hl hr).symm

end

end QSampVerif.HNTest.NativeMeasurement
