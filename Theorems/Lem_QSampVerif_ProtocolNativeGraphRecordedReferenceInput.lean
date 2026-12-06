import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedFrameReference
import Theorems.Lem_QSampVerif_ProtocolFrontVerifier
import Theorems.Lem_QSampVerif_RSPMBQCInputModeLaw

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 13300

namespace QSampVerif.MBQCOriginalRankedGraphRecord

open QAlgorithms QAlgorithms.Complexity HNTest HNTest.RSPMBQCSharedReplay
open NativeFixedTranscript CCZInjection Distillation
open scoped Classical Matrix

noncomputable section

private def referenceTail (P : Prover) : (start count : ℕ) → Path P start count
  | _, 0 => ()
  | start, count+1 =>
    ⟨(match P.steps[start]? with
      | none => ()
      | some _ => fun _ => false), referenceTail P (start+1) count⟩

/-- Fix just the original public angles, terminal phase, and charged
frame. Installing a physical path supplies every raw and Pauli value. -/
def ofPublicTapes {P : Prover} {plans : List MBQCCopyPlan} {S : Type*} [Fintype S] [DecidableEq S]
    {cap start : ℕ}
    (angles : MBQCOriginalCopyChoices (fun j => (mbqcOriginalRosterCuts plans S cap
      (fun i => plans[i].choice.mode) (fun k => nativePacketProverStep P (start+k)) j).Angle) 0 (mbqcPlanEdgeRounds plans))
    (correction : (Σ i : Fin plans.length, Fin plans[i].shape.rows) → ZMod 4)
    (frame : ℕ → Bool) : MBQCOriginalRankedGraphRecord P plans S cap start :=
  ⟨fun _ _ => false, angles, fun _ => (0,0), frame,
    referenceTail P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum, correction⟩

/-- Read the complete original Fourier record at the fixed frame
without changing any of its outer graph or terminal responses. -/
theorem ofPublicTapes_onPath {P : Prover} {plans : List MBQCCopyPlan} {S : Type*} [Fintype S] [DecidableEq S]
    {cap start : ℕ}
    (edge : Path P start (mbqcPlanEdgeRounds plans))
    (terminal : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (angles : MBQCOriginalCopyChoices (fun j => (mbqcOriginalRosterCuts plans S cap
      (fun i => plans[i].choice.mode) (fun k => nativePacketProverStep P (start+k)) j).Angle) 0 (mbqcPlanEdgeRounds plans))
    (correction : (Σ i : Fin plans.length, Fin plans[i].shape.rows) → ZMod 4)
    (f : MBQCOriginalCopyChoices (fun _ => Bool) 0 (mbqcPlanEdgeRounds plans))
    (q : FutureUseMasks (fun j => (mbqcOriginalRosterCuts plans S cap
      (fun i => plans[i].choice.mode) (fun k => nativePacketProverStep P (start+k)) j).width) 0 (mbqcPlanEdgeRounds plans)) :
    (ofPublicTapes (P := P) (plans := plans) (S := S) (cap := cap) (start := start) angles correction
      (MBQCOriginalCopyChoices.table (fun _ => false) 0 (mbqcPlanEdgeRounds plans) f)).onPath edge q terminal =
      (ofLiteralPath (P := P) (p := plans) (S := S) (cap := cap) edge terminal angles correction (fun _ => false) q).withFrameTape f := rfl

/-- The original fixed-frame Fourier term carries the same total
reference before the graph and after the full raw path sum. -/
theorem fixedFrame_reference_complete {P : Prover} {plans : List MBQCCopyPlan} {S : Type*} [Fintype S] [DecidableEq S]
    {cap start : ℕ}
    (angles : MBQCOriginalCopyChoices (fun j => (mbqcOriginalRosterCuts plans S cap
      (fun i => plans[i].choice.mode) (fun k => nativePacketProverStep P (start+k)) j).Angle) 0 (mbqcPlanEdgeRounds plans))
    (correction : (Σ i : Fin plans.length, Fin plans[i].shape.rows) → ZMod 4)
    (frame : MBQCOriginalCopyChoices (fun _ => Bool) 0 (mbqcPlanEdgeRounds plans))
    (hCols : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (u : MBQCOriginalRosterCoherentSide P.n plans S 0) (Ω : Matrix S S ℂ) :
    let count := mbqcPlanEdgeRounds plans
    let width := fun j => (mbqcOriginalRosterCuts plans S cap
      (fun i => plans[i].choice.mode) (fun k => nativePacketProverStep P (start+k)) j).width
    (∑ edge : Path P start count, ∑ q : FutureUseMasks width 0 count,
      ∑ terminal : Path P (start+count) (mbqcOriginalTerminalSizes plans).sum,
        let record := ofLiteralPath (P := P) (p := plans) (S := S) (cap := cap) edge terminal angles correction (fun _ => false) q
        (record.withFrameTape frame).referenceMass hCols u Ω) =
    refMass (liveReference ((i : Fin plans.length) → MBQCOriginalRosterCopyWords plans 0 i) Ω) u.cipher := by
  intro count width
  let template := ofPublicTapes (P := P) (plans := plans) (S := S) (cap := cap) (start := start) angles correction
    (MBQCOriginalCopyChoices.table (fun _ => false) 0 count frame)
  have hFull := template.referenceMass_complete_paths hCols u Ω
  refine Eq.trans ?_ hFull
  exact Finset.sum_congr rfl fun edge _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun terminal _ =>
    congrArg (fun x : MBQCOriginalRankedGraphRecord P plans S cap start => x.referenceMass hCols u Ω)
      (ofPublicTapes_onPath edge terminal angles correction frame q).symm

end

end QSampVerif.MBQCOriginalRankedGraphRecord

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeFixedTranscript RSPMBQCSharedReplay
open scoped Classical Matrix

/-- The private source mode at the original graph slot agrees with the
compiled real or trap choice for that same original live vertex. -/
theorem protocolPreparationFrontSetup_graphMode (source : PublicSource) (b lam : ℕ) (C : TargetCircuit)
    (suffixCap : ℕ) (plans : List MBQCCopyPlan) (i : Fin plans.length)
    (v : MBQCOriginalRosterVertex plans 0 i) :
    let p := protocolPreparationFrontSetup source b lam C suffixCap plans
    let j := mbqcCopySourceSlot plans le_rfl i v.val.1 v.val.2
    p.modes.getD j.val .computational = RSPCopyShape.inputMode plans[i].shape.trapColor v.val.1.val v.val.2.val := by
  intro p j
  let modes := rspCopyModes (plans.map MBQCCopyPlan.shape)
  change (rspPaddedModes (8*protocolScale lam C.encode.length) modes).getD j.val .computational = _
  have hLength : modes.length = mbqcPlanVertices plans := by
    unfold modes
    rw [mbqcSourceModes_width]
    simp only [mbqcPlanVertices,List.map_map,Function.comp_def,MBQCCopyPlan.dimensions]
  have hLt : j.val < modes.length := hLength.symm ▸ j.isLt
  rw [rspPaddedModes,List.getD_append _ _ _ _ hLt]
  exact rspCopyModes_at_plan plans i v.val.1 v.val.2

/-- The exact incoming clear ket of the canonical recorded source cell
is the original copywise graph input times its unchanged spectator. -/
theorem protocolPreparationFrontSetup_graphClear (source : PublicSource) (b lam : ℕ) (C : TargetCircuit)
    (suffixCap : ℕ) (plans : List MBQCCopyPlan) {S : Type*} (η : S → ℂ) :
    let p := protocolPreparationFrontSetup source b lam C suffixCap plans
    let ψ (u : Qubits (mbqcPlanVertices plans)) := ∏ j : Fin (mbqcPlanVertices plans),
      (computationSiteLabel ((p.modes.getD j.val .computational).axis 0) false).unpadded (u j)
    let E := mbqcOriginalRosterInputEquiv plans S
    (fun u : MBQCOriginalRosterBasis plans S 0 => ψ (E u).1 * η (E u).2) =
      mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput plans) η := by
  intro p ψ E
  funext u
  change (∏ j : Fin (mbqcPlanVertices plans),
    (computationSiteLabel ((p.modes.getD j.val .computational).axis 0) false).unpadded ((E u).1 j)) * η (E u).2 = _
  rw [mbqcOriginalRosterInputEquiv_product_live]
  change (∏ i : Fin plans.length, ∏ v : MBQCOriginalRosterVertex plans 0 i,
    (computationSiteLabel ((p.modes.getD (mbqcCopySourceSlot plans le_rfl i v.val.1 v.val.2).val .computational).axis 0)
      false).unpadded (u.1 i v)) * η u.2 = (∏ i : Fin plans.length, mbqcOriginalGraphModeInput plans i (u.1 i)) * η u.2
  apply congrArg (fun z : ℂ => z*η u.2)
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun v _ => ?_
  rw [computationSiteLabel_axis_plain,protocolPreparationFrontSetup_graphMode source b lam C suffixCap plans i v]

/-- The literal unused source and tag ket stays normalized when the
actual majority thread conjugates the physical prover. -/
theorem nativeSourceGraphSpectatorKet_oriented_weight {n r m : ℕ} [NeZero r]
    (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r)) (s : RSPTagVertex r → Bool)
    (label : RSPTagVertex r → Fin 9 → Axis × Bool) (ψ₀ : QState n) (hψ : bornWeight ψ₀ = 1) (conjugate : Bool) :
    let η := nativeSourceGraphSpectatorKet hFit marks s label ψ₀
    bornWeight (if conjugate then star η else η) = 1 := by
  intro η
  have hKet : bornWeight η = 1 := (nativeSourceGraphSpectatorKet_density_norm hFit marks s label ψ₀ hψ).2
  cases conjugate
  · exact hKet
  · change bornWeight (star η) = 1
    simpa only [bornWeight,Pi.star_apply,norm_star] using hKet

end QSampVerif.HNTest.NativeMeasurement
