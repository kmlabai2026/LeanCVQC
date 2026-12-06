import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedFrameRegroup
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedPathEquiv
import Theorems.Lem_QSampVerif_NativeMBQCOriginalTapeTables

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 13200
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel MBQCPadWord RSPMBQCSharedReplay
open Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Inputs (p : List MBQCCopyPlan) := Σ i : Fin p.length, MBQCOriginalRosterVertex p 0 i
private abbrev Letters (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ
private abbrev Frames {p : List MBQCCopyPlan} {e : ℕ} (charged : Fin e ↪ Inputs p) :=
  MBQCOriginalFourierChoice (fun j : Fin (mbqcPlanEdgeRounds p) => decide (j.val ∈ mbqcOriginalMarkedFrameClocks charged))
private abbrev FrameTable {p : List MBQCCopyPlan} {e : ℕ} {charged : Fin e ↪ Inputs p} (f : Frames charged) :=
  MBQCOriginalCopyChoices.table (fun _ => false) 0 (mbqcPlanEdgeRounds p)
    (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 (mbqcPlanEdgeRounds p) f.val)
private abbrev Cuts (P : Prover) (p : List MBQCCopyPlan) (R : Type*) [Fintype R] [DecidableEq R] (cap start : ℕ) :=
  mbqcOriginalRosterCuts p R cap (fun i => p[i].choice.mode) (fun k => nativePacketProverStep P (start+k))
private abbrev Angles (P : Prover) (p : List MBQCCopyPlan) (R : Type*) [Fintype R] [DecidableEq R] (cap start : ℕ) :=
  MBQCOriginalCopyChoices (fun j => (Cuts P p R cap start j).Angle) 0 (mbqcPlanEdgeRounds p)

private theorem sum_paths {E M T J Y : Type*} [Fintype E] [Fintype M] [Fintype T] [Fintype J]
    [AddCommMonoid Y] (r : E → M → T → J → Y) :
    (∑ e : E, ∑ t : T, ∑ m : M, ∑ j : J, r e m t j) = ∑ v : E × M × T, ∑ j : J, r v.1 v.2.1 v.2.2 j := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_prod_type,Finset.sum_comm]

/-- Convert the canonical source record's pointwise complex scaling
to its original real-weighted uniform mean. -/
theorem protocolNativeGraphRecordedReadout_realMean {U O : Type*} [Fintype U]
    (number exponential : ℕ) (branch : U → O → ℂ) (read : O → ℂ)
    (hRead : ∀ o, read o = ((number : ℂ)*(2 : ℂ)^exponential) •
      ((Fintype.card U : ℂ)⁻¹ • ∑ u : U, branch u o)) :
    read = ((number : ℝ)*(2 : ℝ)^exponential) • ((Fintype.card U : ℝ)⁻¹ • ∑ u : U, branch u) := by
  funext o
  rw [hRead]
  simp only [Pi.smul_apply,Finset.sum_apply,Complex.real_smul,smul_eq_mul,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_ofNat,Complex.ofReal_inv]

/-- Reindex one original roster's recorded graph output on a common
physical chart, retaining the literal Bell, edge, Pauli and terminal
records and using the same chronological Fourier tables. -/
theorem protocolNativeGraphOriginalRecordedOutput_commonFrameMeans
    {U A O R B I J F G L M : Type*} [Fintype U] [Fintype A] [Fintype R] [DecidableEq R] [Fintype I] [Fintype J]
    [Fintype F] [Fintype G] [Fintype L] [Fintype M] {e₁ z₁ e₂ z₂ : ℕ}
    (front : ClassicalVerifier) (P : Prover) (x : Str) (stop cap r : ℕ) [NeZero r]
    {p q : List MBQCCopyPlan} (master : MBQCOriginalRankedGraphRecord P p R (front.msgBound x) (stop+1))
    (geometry : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hCols : ∀ i : Fin q.length, 0 < q[i].shape.columns)
    (priorLog : RSPAttemptLog) (E : MBQCOriginalRosterBasis q R 0 ≃ B × R) (ψ φ : B → ℂ)
    (spectator : U → Matrix R J ℂ) (aux : Matrix R R ℂ)
    (equator₁ : Fin e₁ ↪ Inputs q) (comp₁ : Fin z₁ ↪ Inputs q)
    (equator₂ : Fin e₂ ↪ Inputs q) (comp₂ : Fin z₂ ↪ Inputs q)
    (K : Letters e₁ z₁ → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis q R 0) ℂ)
    (H : Letters e₂ z₂ → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis q R 0) ℂ)
    (selected : A ↪ Rows q) (allowL : Letters e₁ z₁ → Prop) (allowR : Letters e₂ z₂ → Prop)
    (observe : Outcome P.steps[stop]? → Path P (stop+1) (mbqcPlanEdgeRounds q) →
      Path P (stop+1+mbqcPlanEdgeRounds q) (mbqcOriginalTerminalSizes q).sum →
      (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ)) (scale : ℝ)
    (upperFrame : F ≃ Frames equator₁) (lowerFrame : G ≃ Frames equator₂)
    (upperLetter : L ≃ Letters e₁ z₁) (lowerLetter : M ≃ Letters e₂ z₂)
    (upperTable : F → ℕ → Bool) (lowerTable : G → ℕ → Bool)
    (hUpper : ∀ f, FrameTable (p := q) (charged := equator₁) (upperFrame f) = upperTable f)
    (hLower : ∀ g, FrameTable (p := q) (charged := equator₂) (lowerFrame g) = lowerTable g)
    (pass : Outcome P.steps[stop]? → Prop)
    (hPass : ∀ a, rspTagReplyAccepted r priorLog ((reply P.steps[stop]? a).take cap) = true ↔ pass a) :
    let bell := P.steps[stop]?
    let msg := (rspVerifierTagMessage r priorLog).take cap
    let start := stop+1
    let sense := front.msgBound x
    let pMode (i : Fin p.length) := p[i].choice.mode
    let qMode (i : Fin q.length) := q[i].choice.mode
    let step (k : ℕ) := nativePacketProverStep P (start+k)
    let hTime : mbqcPlanEdgeRounds p = mbqcPlanEdgeRounds q := congrArg List.sum (mbqcOriginalRoster_geometry_clocks geometry).1
    let hAngle := funext (mbqcOriginalRosterCuts_angleGeometry (S := R) geometry sense pMode qMode step)
    let _chart := Equiv.cast (congrArg₂ (fun α n => MBQCOriginalCopyChoices α 0 n) hAngle hTime)
    let paths := master.literalPhysicalPathEquiv geometry
    let left (u : U) (a : Outcome bell) (i : I) (j : J) (l : L) :=
      mbqcOriginalRosterSourceFourierSide equator₁ comp₁
        (fun ν => if allowL ν then responseKraus bell msg a * K ν i else 0)
        (fun v => ψ (E v).1 * spectator u (E v).2 j) (upperLetter l)
    let right (u : U) (a : Outcome bell) (i : I) (j : J) (l : M) :=
      mbqcOriginalRosterSourceFourierSide equator₂ comp₂
        (fun ν => if allowR ν then responseKraus bell msg a * H ν i else 0)
        (fun v => φ (E v).1 * spectator u (E v).2 j) (lowerLetter l)
    let row (u : U) (a : Outcome bell) (i : I) (θ : Angles P p R sense start) (τ : Rows p → ZMod 4)
        (f : F × L) (g : G × M) (raw : master.LiteralPhysicalPath) (j : J) :=
      let masterAt := MBQCOriginalRankedGraphRecord.ofLiteralPath (P := P) (p := p) (S := R) (cap := sense)
        raw.1 raw.2.2 θ τ (fun _ => false) raw.2.1
      let observed := paths raw
      let current := masterAt.transport geometry
      current.selectedPairedOutput hCols (left u a i j f.2) (right u a i j g.2)
        (MBQCOriginalCopyChoices.ofFunction (upperTable f.1) 0 current.count)
        (MBQCOriginalCopyChoices.ofFunction (lowerTable g.1) 0 current.count)
        selected aux (observe a observed.1 observed.2.2)
    (scale • ((Fintype.card U : ℝ)⁻¹ • ∑ u : U,
      protocolNativeGraphOriginalRecordedOutput front P x stop cap r q hCols priorLog E ψ φ (spectator u) aux
        equator₁ comp₁ equator₂ comp₂ K H selected allowL allowR observe)) =
      ∑ f : F × L, ∑ g : G × M, graphRecordedFrameMean scale pass fun u a i θ τ =>
        ∑ raw : master.LiteralPhysicalPath, ∑ j : J, row u a i θ τ f g raw j := by
  intro bell msg start sense pMode qMode step hTime hAngle chart paths left right row
  let pass' (a : Outcome bell) := rspTagReplyAccepted r priorLog ((reply bell a).take cap) = true
  let l := upperFrame.prodCongr upperLetter
  let h := lowerFrame.prodCongr lowerLetter
  let correction := (mbqcOriginalRosterGeometryRows geometry).arrowCongr (Equiv.refl (ZMod 4))
  let rawRow (u : U) (a : Outcome bell) (i : I) (θ : Angles P q R sense start) (τ : Rows q → ZMod 4)
      (f : Frames equator₁ × Letters e₁ z₁) (g : Frames equator₂ × Letters e₂ z₂)
      (raw : (master.transport geometry).LiteralPhysicalPath) (j : J) :=
    let current := MBQCOriginalRankedGraphRecord.ofLiteralPath (P := P) (p := q) (S := R) (cap := sense)
      raw.1 raw.2.2 θ τ (fun _ => false) raw.2.1
    let G := mbqcOriginalRosterSourceFourierSide equator₁ comp₁
      (fun ν => if allowL ν then responseKraus bell msg a * K ν i else 0) (fun v => ψ (E v).1 * spectator u (E v).2 j)
    let H := mbqcOriginalRosterSourceFourierSide equator₂ comp₂
      (fun ν => if allowR ν then responseKraus bell msg a * H ν i else 0) (fun v => φ (E v).1 * spectator u (E v).2 j)
    current.selectedPairedOutput hCols (G f.2) (H g.2)
      (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 current.count f.1.val)
      (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 current.count g.1.val)
      selected aux (observe a raw.1 raw.2.2)
  have hSum := protocolNativeGraphOriginalRecordedOutput_frameMeans front P x stop cap r q hCols priorLog E ψ φ
    spectator aux equator₁ comp₁ equator₂ comp₂ K H selected allowL allowR observe scale
  refine hSum.trans ?_
  rw [← l.sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← h.sum_comp]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hPaths (u : U) (a : Outcome bell) (i : I) (θ : Angles P q R sense start) (τ : Rows q → ZMod 4) :
      (∑ edge : Path P start (master.transport geometry).count, ∑ tail : (master.transport geometry).Tail,
        ∑ q : FutureUseMasks (master.transport geometry).width 0 (master.transport geometry).count,
          ∑ j : J, rawRow u a i θ τ (l f) (h g) (edge,q,tail) j) =
      ∑ raw : (master.transport geometry).LiteralPhysicalPath, ∑ j : J, rawRow u a i θ τ (l f) (h g) raw j :=
    sum_paths fun edge q tail j => rawRow u a i θ τ (l f) (h g) (edge,q,tail) j
  change graphRecordedFrameMean scale pass' (fun u a i θ τ =>
    ∑ edge : Path P start (master.transport geometry).count, ∑ tail : (master.transport geometry).Tail,
      ∑ q : FutureUseMasks (master.transport geometry).width 0 (master.transport geometry).count,
        ∑ j : J, rawRow u a i θ τ (l f) (h g) (edge,q,tail) j) = _
  simp only [hPaths]
  rw [graphRecordedFrameMean_reindexPublic scale pass pass' hPass chart correction]
  apply congrArg (graphRecordedFrameMean scale pass)
  funext u a i θ τ
  rw [← paths.sum_comp]
  refine Finset.sum_congr rfl fun raw _ => Finset.sum_congr rfl fun j _ => ?_
  let Record := MBQCOriginalRankedGraphRecord P q R sense start
  let n := mbqcPlanEdgeRounds q
  let actual : Record := MBQCOriginalRankedGraphRecord.ofLiteralPath (paths raw).1 (paths raw).2.2
    (chart θ) (correction τ) (fun _ => false) (paths raw).2.1
  let carried : Record := (MBQCOriginalRankedGraphRecord.ofLiteralPath (P := P) (p := p) (S := R) (cap := sense)
    raw.1 raw.2.2 θ τ (fun _ => false) raw.2.1).transport geometry
  let frame := MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 n
  let install (table : ℕ → Bool) := MBQCOriginalCopyChoices.ofFunction table 0 n
  let evaluate (r : Record) (f' g' : MBQCOriginalCopyChoices (fun _ => Bool) 0 n) :=
    r.selectedPairedOutput hCols (left u a i j f.2) (right u a i j g.2) f' g'
      selected aux (observe a (paths raw).1 (paths raw).2.2)
  have hRecord : carried = actual := MBQCOriginalRankedGraphRecord.ofLiteralPath_transport geometry sense start
    raw.1 raw.2.2 θ τ (fun _ => false) raw.2.1
  have hFrameL : install (upperTable f.1) = frame (upperFrame f.1).val :=
    (congrArg install (hUpper f.1).symm).trans
      (MBQCOriginalCopyChoices.ofFunction_table (fun _ => false) 0 n (frame (upperFrame f.1).val))
  have hFrameR : install (lowerTable g.1) = frame (lowerFrame g.1).val :=
    (congrArg install (hLower g.1).symm).trans
      (MBQCOriginalCopyChoices.ofFunction_table (fun _ => false) 0 n (frame (lowerFrame g.1).val))
  change evaluate actual (frame (upperFrame f.1).val) (frame (lowerFrame g.1).val) =
    evaluate carried (install (upperTable f.1)) (install (lowerTable g.1))
  exact (congrArg (fun record => evaluate record _ _) hRecord.symm).trans
    (congrArg₂ (evaluate carried) hFrameL.symm hFrameR.symm)

end

end QSampVerif.HNTest.NativeMeasurement
