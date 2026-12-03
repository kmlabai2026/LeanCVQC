import Theorems.Lem_QSampVerif_RSPHonestTagConditioning
import Theorems.Lem_QSampVerif_RSPHonestAttemptPreparation

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid
open scoped Classical

noncomputable section

variable {r : ℕ} [NeZero r] (d : HonestRSPSchedule r)
variable {S : QFHEScheme} {κ L : ℕ}

abbrev HonestRSPSchedule.SelectedBranches (S : QFHEScheme) (κ L : ℕ) :=
  (RSPTagVertex r → d.AttemptDraw S κ L) × (RSPTagVertex r → d.AttemptSpectator)

abbrev HonestRSPSchedule.SelectedBranchValid (a : d.SelectedBranches S κ L) : Prop :=
  ∀ v, (a.1 v).2.2 = fun _ => false

/-- Identify kept draws with their two literal preparation fields, first
reply and spectator assignment. The reserved second reply has a unique
nonzero contribution, namely the all-zero report. -/
def HonestRSPSchedule.selectedBranchEquiv (ref : Fin 11 ↪ Fin d.attempt.n)
    (hRef : d.reference = nineReference ref) :
    {a : d.SelectedBranches S κ L // d.SelectedBranchValid a} ≃
      (Fin (r * r) → PreparationBranchAtLength S κ L (d.localStep 0) ref (Question.frameWidth 9)) := by
  let vertex := rspTagVertexOrder r
  let spec : d.AttemptSpectator ≃ Qubits 2 × (Outside ref → Bool) :=
    (Equiv.cast (congrArg (fun e : Fin 9 ↪ Fin d.attempt.n => Outside e → Bool) hRef)).trans
      (sourceReferenceSpectators ref)
  refine
    { toFun := fun a i =>
        let v := vertex.symm i
        let x := a.val.1 v
        (x.1.1, x.1.2, x.2.1, spec (a.val.2 v))
      invFun := fun b =>
        ⟨(fun v => let x := b (vertex v); ((x.1, x.2.1), (x.2.2.1, fun _ => false)),
          fun v => spec.symm (b (vertex v)).2.2.2), fun _ => rfl⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro a
    apply Subtype.ext
    apply Prod.ext
    · funext v
      simp only [Equiv.symm_apply_apply]
      exact Prod.ext rfl (Prod.ext rfl (a.2 v).symm)
    · funext v
      simp only [Equiv.symm_apply_apply]
  · intro b
    funext i
    simp only [Equiv.apply_symm_apply]

/-- Sum the selected-branch contributions after dropping the forced-zero
second reports. -/
theorem HonestRSPSchedule.sum_selectedBranches {X : Type*} [AddCommMonoid X]
    (f : d.SelectedBranches S κ L → X)
    (hSupport : ∀ a, ¬d.SelectedBranchValid a → f a = 0)
    (ref : Fin 11 ↪ Fin d.attempt.n) (hRef : d.reference = nineReference ref) :
    (∑ a : d.SelectedBranches S κ L, f a) =
      ∑ b, f ((d.selectedBranchEquiv ref hRef).symm b).val := by
  let e := d.selectedBranchEquiv (S := S) (κ := κ) (L := L) ref hRef
  calc
    _ = ∑ a : d.SelectedBranches S κ L, if d.SelectedBranchValid a then f a else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      split
      · rfl
      · exact hSupport a ‹¬d.SelectedBranchValid a›
    _ = ∑ a : {a : d.SelectedBranches S κ L // d.SelectedBranchValid a}, f a.val := by
      have hUniv : (Finset.univ : Finset {a : d.SelectedBranches S κ L // d.SelectedBranchValid a}) =
          Finset.univ.subtype fun a => d.SelectedBranchValid a := by
        ext a
        simp
      rw [← Finset.sum_filter, hUniv, Finset.sum_subtype_eq_sum_filter]
    _ = _ := (e.symm.sum_comp (fun a => f a.val)).symm

theorem HonestRSPSchedule.selectedBranchEquiv_draw (ref : Fin 11 ↪ Fin d.attempt.n)
    (hRef : d.reference = nineReference ref)
    (b : Fin (r * r) → PreparationBranchAtLength S κ L (d.localStep 0) ref (Question.frameWidth 9))
    (v : RSPTagVertex r) :
    let x := b (rspTagVertexOrder r v)
    ((d.selectedBranchEquiv ref hRef).symm b).val.1 v =
      ((x.1, x.2.1), (x.2.2.1, fun _ => false)) := rfl

private theorem readSourceSlice {n : ℕ} (ref : Fin 11 ↪ Fin n) (e : Fin 9 ↪ Fin n)
    (h : e = nineReference ref) (p : Qubits 2 × (Outside ref → Bool)) (u : Qubits 9) :
    let spec := (Equiv.cast (congrArg (fun wire : Fin 9 ↪ Fin n => Outside wire → Bool) h)).trans
      (sourceReferenceSpectators ref)
    (wireSubsetBasisEquiv e).symm (u, spec.symm p) =
      (wireSubsetBasisEquiv ref).symm (sourceAuxSplit.symm (u, p.1), p.2) := by
  subst e
  let s := (sourceReferenceSpectators ref).symm p
  change (wireSubsetBasisEquiv (nineReference ref)).symm (u, s) = _
  have hs := sourceReferenceSpectators_slice ref u s
  dsimp only at hs
  rw [show sourceReferenceSpectators ref s = p from (sourceReferenceSpectators ref).apply_symm_apply p] at hs
  exact hs

theorem HonestRSPSchedule.selectedBranchEquiv_slice (ref : Fin 11 ↪ Fin d.attempt.n)
    (hRef : d.reference = nineReference ref)
    (b : Fin (r * r) → PreparationBranchAtLength S κ L (d.localStep 0) ref (Question.frameWidth 9))
    (v : RSPTagVertex r) (u : Qubits 9) :
    let p := (b (rspTagVertexOrder r v)).2.2.2
    (wireSubsetBasisEquiv d.reference).symm (u, ((d.selectedBranchEquiv ref hRef).symm b).val.2 v) =
      (wireSubsetBasisEquiv ref).symm (sourceAuxSplit.symm (u, p.1), p.2) :=
  readSourceSlice ref d.reference hRef (b (rspTagVertexOrder r v)).2.2.2 u

end

end QSampVerif.HNTest.NativeMeasurement
