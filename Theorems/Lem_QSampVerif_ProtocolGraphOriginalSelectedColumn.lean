import Theorems.Lem_QSampVerif_NativeMBQCOriginalSelectedColumnRestriction
import Theorems.Lem_QSampVerif_ProtocolGraphFourOriginalSelectedInput
import Theorems.Lem_QSampVerif_ProtocolOriginalCleanGraphLeaf

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode PauliBinary NativeFixedTranscript
open MBQCRealTrajectory
open scoped Classical Matrix

noncomputable section

private theorem logicalSelectedColumn {k : PreparationTreeKind} {v : ℕ} (hv : 1 ≤ v)
    {π : Equiv.Perm (Fin (3*7^v))} {order : Bool} (plan : MBQCCopyPlan)
    (hPlan : plan = fixedGateSlotCopyPlan (k.preparationSlots v π order) none)
    (hRows : 2 ≤ plan.shape.rows) (t : Fin (k.resourceRows v) → Fin plan.shape.rows)
    (hRow : ∀ r, (t r).val = r.val) :
    let angle r c := plan.angles.getD (c*plan.shape.rows+r) 0
    let out := logicalOutput hRows angle plan.shape.columns (MBQCRecordedCopy.plusRows plan.shape.rows)
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ b : Fin plan.shape.rows → Bool,
      out b = z * (k.plainResourceColumn v order π ((bitsEquiv _).symm (b ∘ t)) * ((Real.sqrt 2 : ℂ)⁻¹)^3) := by
  subst plan
  have ht : t = k.resourceEmbedding v := funext fun r => Fin.ext (hRow r)
  rw [ht]
  exact k.originalClearGraphOutput v hv order π

variable {v depth bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)

private abbrev Plans (v depth bits : ℕ) (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) :=
  preparationRosterPlans v depth bits π jobs tapes

private abbrev U (v : ℕ) {jobs : List PreparationTreeKind} {depth : ℕ} (a : PreparationRosterLeaf depth jobs) :=
  Fin (jobs[a.1].resourceRows v)

private abbrev W (plans : List MBQCCopyPlan) (i : Fin plans.length) := Fin plans[i].shape.rows

/-- Associate the original selected roster addresses by leaf, keeping
every physical graph row in the original controller placement. -/
def originalRosterTerminalByLeaf :
    (Σ a : PreparationRosterLeaf depth jobs, U v a) ↪ (Σ i, W (Plans v depth bits π jobs tapes) i) :=
  let E : (Σ a : PreparationRosterLeaf depth jobs, U v a) ≃ PreparedRosterAddress v depth jobs :=
    ⟨fun a => ⟨a.1.1,a.1.2,a.2⟩, fun a => ⟨⟨a.1,a.2.1⟩,a.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  E.toEmbedding.trans R.originalRosterTerminalEmbedding

theorem originalRosterTerminalByLeaf_apply (a : PreparationRosterLeaf depth jobs) (r : U v a) :
    R.originalRosterTerminalByLeaf ⟨a,r⟩ = R.originalRosterTerminalEmbedding ⟨a.1,a.2,r⟩ := rfl

theorem originalRosterTerminalByLeaf_copy (a : Σ a : PreparationRosterLeaf depth jobs, U v a) :
    (R.originalRosterTerminalByLeaf a).1 = R.originalRosterLeafCopyEmbedding a.1 := rfl

/-- The retained column for an undamaged original real-copy record is
the exact normalized ideal resource column, times the scalar of that
record and the three unused padded graph rows. -/
theorem originalRosterSelectedColumn_clean {k : ℕ} (hv : 1 ≤ v)
    (hk : mbqcPlanEdgeRounds (Plans v depth bits π jobs tapes) ≤ k)
    (T : MBQCOriginalRosterRealRecords (Plans v depth bits π jobs tapes))
    (factor : ∀ i, (W (Plans v depth bits π jobs tapes) i → Bool) → ℂ)
    (d : {i : Σ i, W (Plans v depth bits π jobs tapes) i // i ∉ Set.range R.originalRosterTerminalByLeaf} → Bool)
    (a : PreparationRosterLeaf depth jobs) :
    let plans := Plans v depth bits π jobs tapes
    let i := R.originalRosterLeafCopyEmbedding a
    let row := mbqcOriginalRosterTerminalVertex plans hk i (T.positiveColumns i)
    T.angles i = (fun r c => plans[i].angles.getD (c*plans[i].shape.rows+r) 0) →
    T.flip i = (fun _ _ => false) → T.input i = MBQCRecordedCopy.plusRows plans[i].shape.rows →
    (∀ b, factor i b = T.factor k i (b ∘ row)) →
    ∃ c : ℂ, (fun x =>
      mbqcOriginalSelectedLeafColumn (U v) (W plans) R.originalRosterLeafCopyEmbedding R.originalRosterTerminalByLeaf
        factor d a ((bitsEquiv _).toFun x)) = c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π := by
  intro plans i row hAngle hFlip hInput hFactor
  let kind := jobs[a.1]
  let order := R.originalJobSecret a.1
  let plan := plans[i]
  let tape := preparationRunTapeFromWord kind depth bits (tapes[a.1.val]'(R.rows ▸ a.1.isLt))
  have hSecret : order = tape.order := by
    unfold order originalJobSecret secrets tape preparationRunTapeFromWord
    exact List.getElem_map (fun w : Str => w.getD 0 false) (l := tapes) (i := a.1.val)
  have hPlan : plan = fixedGateSlotCopyPlan (kind.preparationSlots v π order) none :=
    (R.originalRosterLeafCopy_plan a).trans (congrArg (fun b => fixedGateSlotCopyPlan (kind.preparationSlots v π b) none) hSecret.symm)
  let t (r : U v a) : W plans i := (R.originalRosterTerminalEmbedding ⟨a.1,a.2,r⟩).2
  have hRow (r : U v a) : R.originalRosterTerminalByLeaf ⟨a,r⟩ = ⟨i,t r⟩ := rfl
  have hVal (r : U v a) : (t r).val = r.val := rfl
  have hRows : 2 ≤ plan.shape.rows := by rw [hPlan]; exact Nat.le_add_left 2 _
  obtain ⟨z,_,hOut⟩ := logicalSelectedColumn hv plan hPlan hRows t hVal
  let record := ((List.finRange plans[i].shape.columns).map
    (pauliRecordedColumnScalar (fun _ _ => false) (T.sign i) (T.decoded i))).prod
  let c := record * z * ((Real.sqrt 2 : ℂ)⁻¹)^3
  let ideal (u : U v a → Bool) := kind.plainResourceColumn v order π ((bitsEquiv _).symm u)
  have hColumn (b : W plans i → Bool) : factor i b = c * ideal (b ∘ t) := by
    have he := T.factor_terminal_noFlip hk i hRows hFlip b
    change T.factor k i (b ∘ row) = record * logicalOutput hRows (T.angles i) plans[i].shape.columns (T.input i) b at he
    rw [hFactor b,he,hAngle,hInput,hOut b]
    simp only [c,ideal]
    ring
  have h := mbqcOriginalSelectedLeafColumn_of_restriction (U v) (W plans) R.originalRosterLeafCopyEmbedding
    R.originalRosterTerminalByLeaf factor d a t ideal c hRow hColumn
  refine ⟨c,funext fun x => ?_⟩
  let E := bitsEquiv (kind.resourceRows v)
  have hx := congrFun h (E x)
  change _ = c * kind.plainResourceColumn v order π (E.symm (E x)) at hx
  rw [E.symm_apply_apply] at hx
  exact hx

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
