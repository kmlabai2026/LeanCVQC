import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourComplementMass

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 11800
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode NativeFixedTranscript PauliBinary
open FourOriginalClearFrontier
open scoped Classical Matrix

noncomputable section

private abbrev Leaves (d : ℕ) (jobs : List PreparationTreeKind) := PreparationRosterLeaf d jobs
private abbrev Rows (v d : ℕ) (jobs : List PreparationTreeKind) := Σ a : Leaves d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev CCZRows (v d : ℕ) (jobs : List PreparationTreeKind) := {a : Rows v d jobs // ¬ jobs[a.1.1] ≠ .ccz}
private abbrev Columns (v d : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → Word (jobs[j].resourceRows v) → ℂ

attribute [local irreducible] originalRosterCCZGraphComplement originalRosterGraphColumnVector

private theorem rosterWordProduct_weight {L A : Type*} [Fintype L] [Fintype A] [DecidableEq A]
    (width : L → ℕ) (rows : (Σ i, Fin (width i)) ≃ A) (columns : ∀ i, Word (width i) → ℂ) :
    bornWeight (fun z : A → Bool => ∏ i, columns i ((bitsEquiv _).symm (fun r => z (rows ⟨i,r⟩)))) =
      ∏ i, vectorWeight (columns i) := by
  let E : (A → Bool) ≃ (∀ i, Word (width i)) := (Equiv.arrowCongr rows.symm (Equiv.refl Bool)).trans
    ((Equiv.piCurry (fun i (_ : Fin (width i)) => Bool)).trans (Equiv.piCongrRight (fun i => (bitsEquiv (width i)).symm)))
  calc
    _ = ∑ q : ∀ i, Word (width i), ‖∏ i, columns i (q i)‖^2 := Fintype.sum_equiv E _ _ fun _ => rfl
    _ = _ := by
      simp only [norm_prod,← Finset.prod_pow,vectorWeight]
      exact (Fintype.prod_sum (fun i x => ‖columns i x‖^2)).symm

private theorem originalRosterCCZGraphComplement_weight {v d : ℕ} {jobs : List PreparationTreeKind}
    (columns : Columns v d jobs) :
    bornWeight (fun z : CCZRows v d jobs → Bool => originalRosterCCZGraphComplement columns (fun _ : Unit => 1) (z,())) =
      ∏ a : {l : Leaves d jobs // jobs[l.1] = .ccz}, vectorWeight (columns a.val.1 a.val.2) := by
  let L := {l : Leaves d jobs // jobs[l.1] = .ccz}
  let L' := {l : Leaves d jobs // ¬ jobs[l.1] ≠ .ccz}
  let W (l : Leaves d jobs) := Fin (jobs[l.1].resourceRows v)
  let E : L ≃ L' := Equiv.subtypeEquivProp (funext fun l => propext not_not.symm)
  let rows : (Σ a : L, W a.val) ≃ CCZRows v d jobs :=
    (Equiv.sigmaCongrLeft (β := fun a : L' => W a.val) E).trans
      (Equiv.subtypeSigmaEquiv W (fun l => ¬ jobs[l.1] ≠ .ccz)).symm
  have hRows (a : L) (r : W a.val) : rows ⟨a,r⟩ = ⟨⟨a.val,r⟩,not_not_intro a.property⟩ := rfl
  let width (l : L) := jobs[l.val.1].resourceRows v
  let col (l : L) : Word (width l) → ℂ := columns l.val.1 l.val.2
  let tensor (z : CCZRows v d jobs → Bool) := ∏ i : L, col i ((bitsEquiv _).symm (fun r => z (rows ⟨i,r⟩)))
  let physical (z : CCZRows v d jobs → Bool) := originalRosterCCZGraphComplement columns (fun _ : Unit => 1) (z,())
  let mass := ∏ i : L, vectorWeight (col i)
  have hTensor (z : CCZRows v d jobs → Bool) : physical z = tensor z := by
    simp only [physical,originalRosterCCZGraphComplement,tensor,col,hRows,mul_one,width]
    exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
  have hMass : bornWeight tensor = mass :=
    @rosterWordProduct_weight L (CCZRows v d jobs) inferInstance inferInstance inferInstance width rows col
  exact @Eq.trans ℝ (bornWeight physical) (bornWeight tensor) mass (congrArg bornWeight (funext hTensor)) hMass

/-- The Four clear weight and the unopened CCZ clear weight account
for the full selected graph norm exactly, before any continuation or
uniform terminal pad is applied. -/
theorem originalRosterGraphFour_inputWeight {v d : ℕ} {jobs : List PreparationTreeKind}
    (V : ∀ i : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v i))) (s : FourJobs jobs → ℂ)
    (columns : Columns v d jobs) :
    let pattern (j : FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    ∀ (F : FourOriginalRosterClear d (originalRosterWidth jobs v) pattern V s 0),
    (∀ i l, (F i).columns l = columns (originalRosterJobIndex jobs i) (fourLeafIndex d i l.val)) →
    F.weight * bornWeight (fun z : CCZRows v d jobs → Bool => originalRosterCCZGraphComplement columns (fun _ : Unit => 1) (z,())) =
      bornWeight (fun z : Rows v d jobs → Bool => originalRosterGraphColumnVector columns (fun _ : Unit => 1) (z,())) := by
  intro pattern F hColumns
  let value (l : Leaves d jobs) := vectorWeight (columns l.1 l.2)
  let e := fourRosterLeafEquiv jobs d
  have hJob (i : FourJobs jobs) : (F i).weight = ∏ l : Fin (4^d), value (e ⟨i,l⟩).val := by
    unfold FourOriginalClearFrontier.weight
    rw [← (fourRosterInitialLive d i).symm.prod_comp]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [hColumns]
    rfl
  have hFour : F.weight = ∏ l ∈ Finset.univ.filter (fun l : Leaves d jobs => jobs[l.1] ≠ .ccz), value l := by
    simp only [FourOriginalRosterClear.weight,hJob]
    rw [← Fintype.prod_sigma (fun t => value (e t).val),e.prod_comp (fun l => value l.val)]
    exact (Finset.prod_subtype _ (by simp) value).symm
  have hCCZ : bornWeight (fun z : CCZRows v d jobs → Bool => originalRosterCCZGraphComplement columns (fun _ : Unit => 1) (z,())) =
      ∏ l ∈ Finset.univ.filter (fun l : Leaves d jobs => ¬ jobs[l.1] ≠ .ccz), value l :=
    (originalRosterCCZGraphComplement_weight (v := v) (d := d) (jobs := jobs) columns).trans
      ((Finset.prod_subtype _ (by simp) value).symm)
  have hGraph : bornWeight (fun z : Rows v d jobs → Bool => originalRosterGraphColumnVector columns (fun _ : Unit => 1) (z,())) =
      ∏ l, value l := by
    let width (l : Leaves d jobs) := jobs[l.1].resourceRows v
    let col (l : Leaves d jobs) : Word (width l) → ℂ := columns l.1 l.2
    let tensor (z : Rows v d jobs → Bool) := ∏ l, col l ((bitsEquiv _).symm (fun r => z ⟨l,r⟩))
    let physical (z : Rows v d jobs → Bool) := originalRosterGraphColumnVector columns (fun _ : Unit => 1) (z,())
    let mass := ∏ l, value l
    have hTensor (z : Rows v d jobs → Bool) : physical z = tensor z := by
      simp only [physical,originalRosterGraphColumnVector,mbqcOriginalTerminalLeafProduct,id_eq,mul_one,tensor,col,width]
    have hMass : bornWeight tensor = mass :=
      @rosterWordProduct_weight (Leaves d jobs) (Rows v d jobs) inferInstance inferInstance inferInstance width (Equiv.refl _) col
    exact @Eq.trans ℝ (bornWeight physical) (bornWeight tensor) mass (congrArg bornWeight (funext hTensor)) hMass
  rw [hFour,hCCZ,hGraph,Finset.prod_filter_mul_prod_filter_not]

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
