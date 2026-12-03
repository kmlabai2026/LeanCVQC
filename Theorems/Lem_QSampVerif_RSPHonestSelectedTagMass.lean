import Theorems.Lem_QSampVerif_RSPHonestSelectedBranches

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid HonestSourceEval
open BoundedStackExecution Turing
open scoped Classical Matrix

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {r : ℕ} [NeZero r] (d : HonestRSPSchedule r)
variable {S : QFHEScheme} {κ L bits : ℕ}

/-- The preparation packet from one selected cryptographic draw. -/
def HonestRSPSchedule.preparationDrawPacket (w : Fin 9 → Axis) (b : d.AttemptDraw S κ L) : Str :=
  let key := S.gen κ L (List.ofFn b.1.1)
  tup [key.2, S.enc κ key.1 (prepCode w) (List.ofFn b.1.2)]

/-- The exact state of a selected attempt when the second report is the
fixed blank response to its reserved preparation slot. -/
def HonestRSPSchedule.preparationDrawState (w : Fin 9 → Axis) (b : d.AttemptDraw S κ L) : QState d.attempt.n :=
  let step := d.localStep 0
  if b.2.2 = (fun _ => false) then project step.outW b.2.1
    (runLayered step.circ (loadX step.inW (padEnc (d.preparationDrawPacket w b)) (zeroState d.attempt.n))) else 0

omit [NeZero r] in
/-- Every choice of the cryptographic coins contributes a unit Born mass
over its honest preparation reports. -/
theorem HonestRSPSchedule.preparationDrawState_sum (w : Fin 9 → Axis) :
    (∑ b : d.AttemptDraw S κ L, bornWeight (d.preparationDrawState w b)) =
      (2 : ℝ) ^ S.genCoins κ L * (2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9) := by
  let first := d.localStep 0
  let mass (c : RSPAttemptCipherCoins S κ L) (a : Qubits first.outW.length) :=
    bornWeight (project first.outW a (runLayered first.circ
      (loadX first.inW (padEnc (d.preparationDrawPacket w (c, (a, fun _ => false)))) (zeroState d.attempt.n))))
  have hOthers (c : RSPAttemptCipherCoins S κ L) (a : Qubits first.outW.length) :
      (∑ b : Qubits (d.localStep 1).outW.length, bornWeight (d.preparationDrawState w (c, (a, b)))) = mass c a := by
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp [HonestRSPSchedule.preparationDrawState, mass, first]
    · intro b _ hb
      simp [HonestRSPSchedule.preparationDrawState, hb, bornWeight]
    · simp
  have hFirst (c : RSPAttemptCipherCoins S κ L) : (∑ a : Qubits first.outW.length, mass c a) = 1 := by
    let packet := d.preparationDrawPacket w (c, (fun _ => false, fun _ => false))
    change (∑ a, bornWeight (project first.outW a
      (runLayered first.circ (loadX first.inW (padEnc packet) (zeroState d.attempt.n))))) = _
    rw [bornWeight_sum_project]
    exact (runLayered_preserves_born_weight _ _).trans ((bornWeight_loadX _ _ _).trans (bornWeight_zeroState _))
  change (∑ b : RSPAttemptCipherCoins S κ L × (Qubits first.outW.length × Qubits (d.localStep 1).outW.length),
    bornWeight (d.preparationDrawState w b)) = _
  rw [Fintype.sum_prod_type]
  have hSum (c : RSPAttemptCipherCoins S κ L) :
      (∑ a : Qubits first.outW.length × Qubits (d.localStep 1).outW.length,
        bornWeight (d.preparationDrawState w (c, a))) = 1 := by
    rw [Fintype.sum_prod_type]
    simpa only [hOthers] using hFirst c
  simp only [hSum]
  simp [Fintype.card_fin, nsmul_eq_mul]

def HonestRSPSchedule.selectedContinuationSum (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
    (other : Outside (d.setupKept C₀ depth modes.length setup hKeep) → d.AttemptDraw S κ L)
    (effect : RSPAttemptLog → Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ) : ℝ :=
  let keep := d.setupKept C₀ depth modes.length setup hKeep
  ∑ b : d.SelectedBranches S κ L,
    let draws := (splitAlong keep).symm (b.1, other)
    let log := d.attemptDrawLog C₀ depth modes (sourceFirstDecoder sourceCircuit.code) setup draws
    let states := d.attemptDrawState C₀ depth modes setup draws
    (quad (effect log) (d.retainedProduct keep states b.2)).re

def HonestRSPSchedule.selectedTagSum (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
    (other : Outside (d.setupKept C₀ depth modes.length setup hKeep) → d.AttemptDraw S κ L) : ℝ :=
  d.selectedContinuationSum C₀ depth modes setup hKeep other (rspRetainedTagEffect r)

/-- A continuation determined by the chronological kept axes and decoded
labels has the same effect on the original log and the compact label log. -/
def RSPRetainedEffectDependsOnLabels
    (effect : RSPAttemptLog → Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ) : Prop :=
  ∀ (axes : Fin (r * r) → Fin 9 → Axis) (labels : Fin (r * r) → Str)
    (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length),
    (∀ v : RSPTagVertex r, (keptAtTagVertex r log hKeep v).axes = axes (rspTagVertexOrder r v)) →
    (∀ v : RSPTagVertex r, (keptAtTagVertex r log hKeep v).label = fun j =>
      (labels (rspTagVertexOrder r v)).getD j.val false) →
    effect (rspTagLabelLog r axes labels) = effect log

/-- With setup and unselected outcomes fixed, summing the literal retained
branches gives exactly the independently initialized QFHE experiment for
any continuation determined by the chronological private labels. -/
theorem HonestRSPSchedule.selectedContinuationSum_eq (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
    (other : Outside (d.setupKept C₀ depth modes.length setup hKeep) → d.AttemptDraw S κ L)
    (ref : Fin 11 ↪ Fin d.attempt.n) (hRef : d.reference = nineReference ref)
    (effect : RSPAttemptLog → Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ)
    (hEffect : RSPRetainedEffectDependsOnLabels effect)
    (hPrep : ∀ (a : Fin d.attempts → d.AttemptDraw S κ L) (v : RSPTagVertex r),
      let i := d.setupKept C₀ depth modes.length setup hKeep v
      d.attemptDrawState C₀ depth modes setup a i = d.preparationDrawState (d.setupKeptAxes C₀ depth modes setup hKeep v) (a i)) :
    let weight := ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))⁻¹
    let axes := fun i => d.setupKeptAxes C₀ depth modes setup hKeep ((rspTagVertexOrder r).symm i)
    weight ^ (r * r) * d.selectedContinuationSum C₀ depth modes setup hKeep other effect =
      rspRetainedPreparationExperimentWith S κ L (d.localStep 0) ref axes effect := by
  let keep := d.setupKept C₀ depth modes.length setup hKeep
  let axes := fun i => d.setupKeptAxes C₀ depth modes setup hKeep ((rspTagVertexOrder r).symm i)
  let weight := ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))⁻¹
  let decode := sourceFirstDecoder sourceCircuit.code
  let draw (b : d.SelectedBranches S κ L) := (splitAlong keep).symm (b.1, other)
  let eval (b : d.SelectedBranches S κ L) :=
    let a := draw b
    let log := d.attemptDrawLog C₀ depth modes decode setup a
    let states := d.attemptDrawState C₀ depth modes setup a
    (quad (effect log) (d.retainedProduct keep states b.2)).re
  have hSelected (b : d.SelectedBranches S κ L) (v : RSPTagVertex r) : draw b (keep v) = b.1 v :=
    splitAlong_selected keep _ v
  have hSupport (b : d.SelectedBranches S κ L) (hn : ¬d.SelectedBranchValid b) : eval b = 0 := by
    obtain ⟨v, hv⟩ := not_forall.mp hn
    let states := d.attemptDrawState C₀ depth modes setup (draw b)
    have hZero : states (keep v) = 0 := by
      change d.attemptDrawState C₀ depth modes setup (draw b) (keep v) = _
      rw [hPrep (draw b) v, hSelected]
      exact if_neg hv
    have hz : d.retainedProduct keep states b.2 = 0 := by
      funext u
      unfold HonestRSPSchedule.retainedProduct
      exact Finset.prod_eq_zero (Finset.mem_univ v) (congrFun hZero _)
    change (quad _ (d.retainedProduct keep states b.2)).re = _
    rw [hz]
    simp [quad]
  change weight ^ (r * r) * (∑ b, eval b) = rspRetainedPreparationExperimentWith S κ L (d.localStep 0) ref axes effect
  rw [d.sum_selectedBranches eval hSupport ref hRef]
  unfold rspRetainedPreparationExperimentWith
  apply congrArg (fun z : ℝ => weight ^ (r * r) * z)
  apply Finset.sum_congr rfl
  intro b _
  let selected := ((d.selectedBranchEquiv ref hRef).symm b).val
  let a := draw selected
  let log := d.attemptDrawLog C₀ depth modes decode setup a
  let states := d.attemptDrawState C₀ depth modes setup a
  have hCount : r * r ≤ log.retained.length :=
    (d.attemptDrawLog_retained_length C₀ depth modes decode setup a).symm ▸ hKeep
  have hDraw (v : RSPTagVertex r) :
      a (keep v) = (( (b (rspTagVertexOrder r v)).1, (b (rspTagVertexOrder r v)).2.1),
        ((b (rspTagVertexOrder r v)).2.2.1, fun _ => false)) :=
    (hSelected selected v).trans (d.selectedBranchEquiv_draw ref hRef b v)
  have hAxis (v : RSPTagVertex r) : axes (rspTagVertexOrder r v) = d.setupKeptAxes C₀ depth modes setup hKeep v := by
    unfold axes
    rw [Equiv.symm_apply_apply]
  let rawLabel (i : Fin (r * r)) := (sourcePreparationBranchData S κ L (d.localStep 0) ref (prepCode (axes i)) (b i)).1
  have hRow (v : RSPTagVertex r) :
      let row := keptAtTagVertex r log hCount v
      row.axes = axes (rspTagVertexOrder r v) ∧
        row.label = fun j => (rawLabel (rspTagVertexOrder r v)).getD j.val false := by
    let x := b (rspTagVertexOrder r v)
    let w := d.setupKeptAxes C₀ depth modes setup hKeep v
    let seed : RSPAttemptCoins S κ L bits := rspAttemptCoinsFromSections (setup (keep v)) (x.1, x.2.1)
    let label (axis : Fin 9 → Axis) := rspAttemptDecode decode (.prepare axis) seed (List.ofFn x.2.2.1)
    have raw := (d.attemptDrawKeptRow_eq_setup C₀ depth modes decode setup a hKeep v).2
    have hEntry : keptAtTagVertex r log hCount v = ⟨(keep v).val, w, fun j => (label w).getD j.val false⟩ := by
      have hKeepRow : d.setupKept C₀ depth modes.length setup hKeep v = keep v := rfl
      rw [hKeepRow, hDraw v] at raw
      exact raw
    refine ⟨(congrArg RSPRetainedPreparation.axes hEntry).trans (hAxis v).symm, ?_⟩
    refine (congrArg RSPRetainedPreparation.label hEntry).trans ?_
    have hL : label (axes (rspTagVertexOrder r v)) = rawLabel (rspTagVertexOrder r v) := by
      unfold label rawLabel decode sourceFirstDecoder rspAttemptDecode sourcePreparationBranchData
      rfl
    change (fun j : Fin 9 => (label w).getD j.val false) = _
    rw [← show axes (rspTagVertexOrder r v) = w from hAxis v, hL]
  have hSameEffect : effect log = effect (rspTagLabelLog r axes rawLabel) :=
    (hEffect axes rawLabel log hCount (fun v => (hRow v).1) (fun v => (hRow v).2)).symm
  change (quad (effect log) (d.retainedProduct keep states selected.2)).re = _
  rw [hSameEffect]
  congr 1
  congr 1
  funext u
  unfold HonestRSPSchedule.retainedProduct
  apply Finset.prod_congr rfl
  intro v _
  let key := S.gen κ L (List.ofFn (b (rspTagVertexOrder r v)).1)
  let msg := tup [key.2, S.enc κ key.1 (prepCode (axes (rspTagVertexOrder r v))) (List.ofFn (b (rspTagVertexOrder r v)).2.1)]
  change d.attemptDrawState C₀ depth modes setup a (keep v)
    ((wireSubsetBasisEquiv d.reference).symm (fun j => u (rspTagReferenceOrder r (v, j)), selected.2 v)) = _
  rw [hPrep a v, hDraw v, ← hAxis]
  rw [d.selectedBranchEquiv_slice ref hRef b v]
  simp only [HonestRSPSchedule.preparationDrawState, if_true]
  rfl

theorem HonestRSPSchedule.selectedTagSum_eq (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
    (other : Outside (d.setupKept C₀ depth modes.length setup hKeep) → d.AttemptDraw S κ L)
    (ref : Fin 11 ↪ Fin d.attempt.n) (hRef : d.reference = nineReference ref)
    (hPrep : ∀ (a : Fin d.attempts → d.AttemptDraw S κ L) (v : RSPTagVertex r),
      let i := d.setupKept C₀ depth modes.length setup hKeep v
      d.attemptDrawState C₀ depth modes setup a i = d.preparationDrawState (d.setupKeptAxes C₀ depth modes setup hKeep v) (a i)) :
    let weight := ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))⁻¹
    let axes := fun i => d.setupKeptAxes C₀ depth modes setup hKeep ((rspTagVertexOrder r).symm i)
    weight ^ (r * r) * d.selectedTagSum C₀ depth modes setup hKeep other =
      rspRetainedPreparationExperiment S κ L (d.localStep 0) ref axes :=
  d.selectedContinuationSum_eq C₀ depth modes setup hKeep other ref hRef (rspRetainedTagEffect r)
    (rspRetainedTagEffect_eq_labelLog) hPrep

/-- The concrete source schedule satisfies the selected preparation rule
with the literal packet and its exact second-report slot. -/
theorem sourceAttemptPreparation_draw (B : TM2ComputableAux Bool Bool)
    [∀ k, Fintype (B.tm.Γ k)] (tag : TagRoundBounds r) (N : ℕ)
    (source : RoundBounds) (capacity : ℕ) (hK : 11 ≤ source.source.k)
    (hStride : scheduleWidth B source capacity ≤ tag.stride)
    (hBase : tag.base = source.pipeline.width B) (hData : N * tag.stride ≤ tag.pipeline.data)
    (C₀ depth : ℕ) (modes : List RSPComputationMode) (setup : Fin N → RSPAttemptSetupCoins bits) :
    let d := HonestRSPSchedule.fromSource B tag N source capacity hK hStride hBase hData
    ∀ (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length N).length)
      (a : Fin N → d.AttemptDraw S κ L) (v : RSPTagVertex r),
      let i := d.setupKept C₀ depth modes.length setup hKeep v
      d.attemptDrawState C₀ depth modes setup a i = d.preparationDrawState (d.setupKeptAxes C₀ depth modes setup hKeep v) (a i) := by
  let d := HonestRSPSchedule.fromSource B tag N source capacity hK hStride hBase hData
  change ∀ (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length N).length)
      (a : Fin N → d.AttemptDraw S κ L) (v : RSPTagVertex r),
      let i := d.setupKept C₀ depth modes.length setup hKeep v
      d.attemptDrawState C₀ depth modes setup a i = d.preparationDrawState (d.setupKeptAxes C₀ depth modes setup hKeep v) (a i)
  intro hKeep a v
  let i : Fin N := d.setupKept C₀ depth modes.length setup hKeep v
  let axes := d.setupKeptAxes C₀ depth modes setup hKeep v
  let tape := d.attemptDrawTape setup a
  have hReq : rspIndexedRequest C₀ depth modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i.val = .prepare axes :=
    (d.attemptDrawKeptRow_eq_setup C₀ depth modes (sourceFirstDecoder sourceCircuit.code) setup a hKeep v).1
  have hCoin : rspAttemptCoinsAt S κ L bits i.val tape = rspAttemptCoinsFromSections (setup i) (a i).1 :=
    d.attemptDrawCoins_at setup a i
  have hPacket : rspAttemptFirstPacket (.prepare axes) (rspAttemptCoinsAt S κ L bits i.val tape) =
      d.preparationDrawPacket axes (a i) := by
    rw [hCoin]
    rfl
  have hState := sourceAttempt_preparation_state B tag N source capacity hK hStride hBase hData
    S κ L bits C₀ depth modes tape i axes hReq (fun j => (a j).2)
  change d.attemptDrawState C₀ depth modes setup a i = d.preparationDrawState axes (a i)
  change d.attemptDrawState C₀ depth modes setup a i = if (a i).2.2 = (fun _ => false) then
    afterFirstReport B source capacity (rspAttemptFirstPacket (.prepare axes) (rspAttemptCoinsAt S κ L bits i.val tape))
      (a i).2.1 else 0 at hState
  rw [hState, hPacket]
  rfl

end

end QSampVerif.HNTest.NativeMeasurement
