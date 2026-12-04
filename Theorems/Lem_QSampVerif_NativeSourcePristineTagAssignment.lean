import Theorems.Lem_QSampVerif_NativeSourcePristineTagTickets
import Theorems.Lem_QSampVerif_NativeSourceCheckedRetainedRows

set_option autoImplicit false
set_option maxRecDepth 8200
set_option maxHeartbeats 2900000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement MarkedSourcePrepass
open scoped Classical

variable {r N : ℕ} (marks : Finset (RSPTagVertex r))

/-- Read the original tag ticket at a physical pristine attempt after
splitting the fixed outside tickets off the payoff. -/
theorem nativeSourceExactTagTicketSplit_fill_selected (e : NativeSourcePristineSite r marks ↪ Fin N)
    (v : NativeSourcePristineSite r marks → Fin 8 → Axis)
    (other : {j : Fin N // j ∉ Set.range e} → Fin 8 → Axis) (i : NativeSourcePristineSite r marks) :
    (nativeSourceExactTagTicketSplit e).symm (v,other) (e i) = v i := by
  let q := nativeSourceExactTagTicketSplit e
  rw [← nativeSourceExactTagTicketSplit_source e (q.symm (v,other)) i,q.apply_symm_apply]

/-- All tickets outside the actual pristine attempt bank are fixed by
the complementary original tape. -/
theorem nativeSourceExactTagTicketSplit_fill_other (e : NativeSourcePristineSite r marks ↪ Fin N)
    (v : NativeSourcePristineSite r marks → Fin 8 → Axis)
    (other : {j : Fin N // j ∉ Set.range e} → Fin 8 → Axis) (i : {j : Fin N // j ∉ Set.range e}) :
    (nativeSourceExactTagTicketSplit e).symm (v,other) i.val = other i := by
  let q := nativeSourceExactTagTicketSplit e
  rw [← nativeSourceExactTagTicketSplit_other e (q.symm (v,other)) i,q.apply_symm_apply]

variable [NeZero r]

/-- If the fixed background labels come from an original pristine
bank, substituting checked coordinates leaves both its computation
bits and every unchecked tag equal to the original values. -/
theorem nativeSourcePristineLabelEquiv_fillFields
    (base : NativeSourcePristineChoice r marks) (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) :
    let e := nativeSourcePristineLabelEquiv r marks
    let z := e.symm ((a,(e base).1.2),(e base).2)
    (∀ v, (z v).2 0 = (base v).2 0) ∧
    (∀ p : NativeSourcePristineUncheckedPort r marks,
      ((z p.val.1).1 p.val.2,(z p.val.1).2 p.val.2.succ) =
      ((base p.val.1).1 p.val.2,(base p.val.1).2 p.val.2.succ)) ∧
    ∀ i : Fin (NativeSourceCheckedCount r marks) × Bool,
      let p := nativeSourcePristineCheckedPort r marks i
      ((z p.1).1 p.2,(z p.1).2 p.2.succ) = (bif i.2 then (a i.1).2 else (a i.1).1) := by
  intro e z
  have h := e.apply_symm_apply ((a,(e base).1.2),(e base).2)
  change e z = _ at h
  refine ⟨fun v => ?_,fun p => ?_,?_⟩
  · have hp := congrArg (fun q => q.2 v) h
    exact (nativeSourcePristineLabelEquiv_computation r marks z v).symm.trans
      (hp.trans (nativeSourcePristineLabelEquiv_computation r marks base v))
  · have hp := congrArg (fun q => q.1.2 p) h
    exact (nativeSourcePristineLabelEquiv_unchecked r marks z p).symm.trans
      (hp.trans (nativeSourcePristineLabelEquiv_unchecked r marks base p))
  · rintro ⟨i,b⟩
    have hp := (nativeSourcePristineLabelEquiv_pair r marks z i).symm.trans (congrArg (fun q => q.1.1 i) h)
    cases b
    · exact congrArg Prod.fst hp
    · exact congrArg Prod.snd hp

/-- The inverse sampling chart places exactly the candidate checked
records in their original native retained rows, at every physical
pristine computation qubit and tag port. -/
theorem NativeSourceOrientationHistory.labels_pristineAssignment {S : QFHEScheme} {κ L n : ℕ}
    {I : Fin (r*r) → Type*} (x : NativeSourceOrientationHistory S κ L n r I)
    (base : NativeSourcePristineChoice r marks) (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (hComp : ∀ v : NativeSourcePristineSite r marks,
      (base v).2 0 = (keptAtTagVertex r x.log x.kept v.val).label 0)
    (hTag : ∀ p : NativeSourcePristineTagPort r marks,
      ((base p.1).1 p.2,(base p.1).2 p.2.succ) = rspTagPrivateLabel r x.log (p.1.val,p.2))
    (v : NativeSourcePristineSite r marks) (j : Fin 9) :
    let e := nativeSourcePristineLabelEquiv r marks
    let z := e.symm ((a,(e base).1.2),(e base).2)
    let comp : Axis := (keptAtTagVertex r x.log x.kept v.val).axes 0
    let axes : Fin 9 → Axis := Fin.cons comp (z v).1
    (axes j,(z v).2 j) = x.labels marks a v.val j := by
  intro e z comp axes
  have hFill := nativeSourcePristineLabelEquiv_fillFields marks base a
  unfold NativeSourceOrientationHistory.labels
  rw [if_neg v.property]
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [axes,Fin.cons_zero,comp]
    exact Prod.ext rfl ((hFill.1 v).trans (hComp v))
  · simp only [axes,Fin.cons_succ]
    by_cases hp : (v,j) ∈ Set.range (nativeSourcePristineCheckedPort r marks)
    · obtain ⟨i,hi⟩ := hp
      let forget (p : NativeSourcePristineTagPort r marks) := (p.1.val,p.2)
      have hPort : rspCheckedTagPort r marks i = (v.val,j) := congrArg forget hi
      have hz := hFill.2.2 i
      change (let p := nativeSourcePristineCheckedPort r marks i
        ((z p.1).1 p.2,(z p.1).2 p.2.succ)) = _ at hz
      dsimp only at hz
      rw [hi] at hz
      rw [hz,← hPort]
      obtain ⟨k,b⟩ := i
      have h := x.log.withCheckedTags_labels_at r marks a x.kept k
      cases b
      · exact h.1.symm
      · exact h.2.symm
    · have hOutside : (v.val,j) ∉ Set.range (rspCheckedTagPort r marks) := by
        rintro ⟨i,hi⟩
        apply hp
        have hs := congrArg (fun p : RSPTagVertex r × Fin 8 => p.2) hi
        have hf := congrArg (fun p : RSPTagVertex r × Fin 8 => p.1) hi
        exact ⟨i,Prod.ext (Subtype.ext hf) hs⟩
      have hh := hFill.2.1 ⟨(v,j),hp⟩
      exact hh.trans ((hTag (v,j)).trans (x.log.withCheckedTags_tag_unchecked r marks a x.kept (v.val,j) hOutside).symm)

end QSampVerif.HNTest.NativeLabel
