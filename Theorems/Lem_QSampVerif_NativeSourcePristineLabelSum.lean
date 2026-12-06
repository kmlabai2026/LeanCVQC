import Theorems.Lem_QSampVerif_NativeSourceOrientationHistory

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms
open scoped Classical

variable (r : ℕ) [NeZero r] (marks : Finset (RSPTagVertex r))

abbrev NativeSourcePristineSite := { v : RSPTagVertex r // v ∉ marks }
abbrev NativeSourcePristineTagPort := NativeSourcePristineSite r marks × Fin 8
abbrev NativeSourcePristineChoice := NativeSourcePristineSite r marks → (Fin 8 → Axis) × Qubits 9

/-- The verifier's original checked ports lie at genuinely pristine
sites. This restricted embedding uses the same full incidence order. -/
noncomputable def nativeSourcePristineCheckedPort :
    Fin (NativeSourceCheckedCount r marks) × Bool ↪ NativeSourcePristineTagPort r marks where
  toFun i :=
    let p := rspCheckedTagPort r marks i
    let e := rspCheckedTagEdgeOrder r marks i.1
    let h : p.1 ∉ marks := by
      cases hb : i.2
      · change (rspTagPort r (e.val,i.2)).1 ∉ marks
        rw [hb,rspTagPort_left]
        exact e.property.1
      · change (rspTagPort r (e.val,i.2)).1 ∉ marks
        rw [hb,rspTagPort_right]
        exact e.property.2
    (⟨p.1,h⟩,p.2)
  inj' u v h := (rspCheckedTagPort r marks).injective (congrArg (fun p => (p.1.val,p.2)) h)

abbrev NativeSourcePristineUncheckedPort :=
  { p : NativeSourcePristineTagPort r marks // p ∉ Set.range (nativeSourcePristineCheckedPort r marks) }

noncomputable instance nativeSourcePristineUncheckedPortFintype : Fintype (NativeSourcePristineUncheckedPort r marks) :=
  Fintype.ofFinite _

private def pristineTagAndComputation : NativeSourcePristineChoice r marks ≃
    ((NativeSourcePristineTagPort r marks → Axis × Bool) × (NativeSourcePristineSite r marks → Bool)) where
  toFun x := (fun p => ((x p.1).1 p.2,(x p.1).2 p.2.succ),fun v => (x v).2 0)
  invFun p v := (fun j => (p.1 (v,j)).1,Fin.cons (p.2 v) (fun j => (p.1 (v,j)).2))
  left_inv x := by
    funext v
    apply Prod.ext
    · rfl
    · funext i
      exact Fin.cases rfl (fun _ => rfl) i
  right_inv x := by
    rcases x with ⟨labels,comp⟩
    rfl

private def pristinePairLabels (I A : Type*) : (I × Bool → A) ≃ (I → A × A) where
  toFun f i := (f (i,false),f (i,true))
  invFun f i := bif i.2 then (f i.1).2 else (f i.1).1
  left_inv f := by funext ⟨i,b⟩; cases b <;> rfl
  right_inv f := rfl

/-- Partition exactly the independently sampled pristine tags and
labels into the checked pairs, the remaining physical tags, and the
unchanged computation bits. Defect sites supply no tag variable here. -/
noncomputable def nativeSourcePristineLabelEquiv : NativeSourcePristineChoice r marks ≃
    (((Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) ×
      (NativeSourcePristineUncheckedPort r marks → Axis × Bool)) × (NativeSourcePristineSite r marks → Bool)) :=
  let port := nativeSourcePristineCheckedPort r marks
  let split := Equiv.piEquivPiSubtypeProd (fun p => p ∈ Set.range port) (fun _ => Axis × Bool)
  let range := Equiv.ofInjective port port.injective
  let pairs := (Equiv.piCongrLeft (fun _ => Axis × Bool) range.symm).trans (pristinePairLabels _ _)
  (pristineTagAndComputation r marks).trans ((split.trans (pairs.prodCongr (Equiv.refl _))).prodCongr (Equiv.refl _))

theorem nativeSourcePristineLabelEquiv_pair (x : NativeSourcePristineChoice r marks)
    (i : Fin (NativeSourceCheckedCount r marks)) :
    let value (p : NativeSourcePristineTagPort r marks) := ((x p.1).1 p.2,(x p.1).2 p.2.succ)
    (nativeSourcePristineLabelEquiv r marks x).1.1 i =
      (value (nativeSourcePristineCheckedPort r marks (i,false)),value (nativeSourcePristineCheckedPort r marks (i,true))) := by
  simp only [nativeSourcePristineLabelEquiv,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map_fst,
    pristineTagAndComputation,pristinePairLabels,Equiv.coe_fn_mk,Equiv.piEquivPiSubtypeProd_apply]
  simp [Equiv.piCongrLeft_apply_eq_cast]

theorem nativeSourcePristineLabelEquiv_unchecked (x : NativeSourcePristineChoice r marks)
    (p : NativeSourcePristineUncheckedPort r marks) :
    (nativeSourcePristineLabelEquiv r marks x).1.2 p = ((x p.val.1).1 p.val.2,(x p.val.1).2 p.val.2.succ) := rfl

theorem nativeSourcePristineLabelEquiv_computation (x : NativeSourcePristineChoice r marks)
    (v : NativeSourcePristineSite r marks) :
    (nativeSourcePristineLabelEquiv r marks x).2 v = (x v).2 0 := rfl

/-- Changing the pristine computation answers preserves every private tag
axis and tag answer in the same original retained row. -/
theorem nativeSourcePristineLabelEquiv_comp_resample
    (checked : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (unchecked : NativeSourcePristineUncheckedPort r marks → Axis × Bool)
    (left right : NativeSourcePristineSite r marks → Bool) :
    let e := nativeSourcePristineLabelEquiv r marks
    let L := e.symm ((checked,unchecked),left)
    let R := e.symm ((checked,unchecked),right)
    (∀ v, (L v).1 = (R v).1) ∧
    (∀ v (j : Fin 8), (L v).2 j.succ = (R v).2 j.succ) ∧
    (∀ v, (L v).2 0 = left v) ∧ (∀ v, (R v).2 0 = right v) := by
  intro e L R
  refine ⟨fun _ => rfl,fun _ _ => rfl,?_,?_⟩
  · intro v
    rw [← nativeSourcePristineLabelEquiv_computation, e.apply_symm_apply]
  · intro v
    rw [← nativeSourcePristineLabelEquiv_computation, e.apply_symm_apply]

/-- The checked coordinates of the physical pristine tape are the
private labels the original verifier reads on those same graph ports. -/
theorem nativeSourcePristineLabelEquiv_checked_of_log (x : NativeSourcePristineChoice r marks)
    (log : RSPAttemptLog)
    (h : ∀ p : NativeSourcePristineTagPort r marks,
      ((x p.1).1 p.2,(x p.1).2 p.2.succ) = rspTagPrivateLabel r log (p.1.val,p.2)) :
    (nativeSourcePristineLabelEquiv r marks x).1.1 =
      (rspCheckedTagAssignments r marks (rspTagPrivateLabel r log)).1 := by
  funext i
  rw [nativeSourcePristineLabelEquiv_pair,rspCheckedTagAssignments_pair]
  exact Prod.ext (h (nativeSourcePristineCheckedPort r marks (i,false)))
    (h (nativeSourcePristineCheckedPort r marks (i,true)))

/-- The finite source sum can average the original checked tag labels
independently while holding the original computation bits and unchecked
pristine tags fixed. -/
theorem nativeSourcePristineLabel_sum {Y : Type*} [AddCommMonoid Y] (f : NativeSourcePristineChoice r marks → Y) :
    (∑ x, f x) = ∑ comp : NativeSourcePristineSite r marks → Bool,
      ∑ unchecked : NativeSourcePristineUncheckedPort r marks → Axis × Bool,
        ∑ checked : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel,
          f ((nativeSourcePristineLabelEquiv r marks).symm ((checked,unchecked),comp)) := by
  rw [← Equiv.sum_comp (nativeSourcePristineLabelEquiv r marks).symm f,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro comp _
  rw [Fintype.sum_prod_type,Finset.sum_comm]

end QSampVerif.HNTest.NativeLabel
