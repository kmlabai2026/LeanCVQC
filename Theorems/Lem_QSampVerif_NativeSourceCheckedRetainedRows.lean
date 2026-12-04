import Theorems.Lem_QSampVerif_NativeSourcePristineLabelSum

set_option autoImplicit false
set_option maxRecDepth 7800
set_option maxHeartbeats 2700000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical

variable {r : ℕ} [NeZero r]

theorem keptAtTagVertex_eq_of_log (left right : RSPAttemptLog) (h : left = right)
    (hl : r*r ≤ left.retained.length) (hr : r*r ≤ right.retained.length) (v : RSPTagVertex r) :
    keptAtTagVertex r left hl v = keptAtTagVertex r right hr v := by
  cases h
  rfl

private theorem rspRetainedPreparation_eq_fields (left right : RSPRetainedPreparation)
    (hAttempt : left.attempt = right.attempt) (hAxes : left.axes = right.axes) (hBits : left.label = right.label) : left = right := by
  cases left
  cases right
  exact RSPRetainedPreparation.mk.injEq .. ▸ ⟨hAttempt,hAxes,hBits⟩

theorem nativeSourceCheckedTags_retained_length (log : RSPAttemptLog) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) :
    (log.withCheckedTags r marks a).retained.length = log.retained.length := by
  simp only [RSPAttemptLog.withCheckedTags,List.length_reverse,List.length_mapIdx]

theorem nativeSourceCheckedTags_attempt_computation (log : RSPAttemptLog) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) (v : RSPTagVertex r)
    (hKeep : r*r ≤ log.retained.length) (hTagged : r*r ≤ (log.withCheckedTags r marks a).retained.length) :
    let clean := keptAtTagVertex r log hKeep v
    let tagged := keptAtTagVertex r (log.withCheckedTags r marks a) hTagged v
    tagged.attempt = clean.attempt ∧ tagged.axes 0 = clean.axes 0 ∧ tagged.label 0 = clean.label 0 := by
  simp only [keptAtTagVertex,RSPAttemptLog.withCheckedTags,List.reverse_reverse,List.get_eq_getElem,List.getElem_mapIdx]
  exact ⟨rfl,rfl,rfl⟩

/-- Relabeling checked pristine ports leaves every field of a marked
record fixed, including its private reported coordinates. -/
theorem nativeSourceCheckedTags_marked_row (log : RSPAttemptLog) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) (v : RSPTagVertex r) (hv : v ∈ marks)
    (hKeep : r*r ≤ log.retained.length) (hTagged : r*r ≤ (log.withCheckedTags r marks a).retained.length) :
    keptAtTagVertex r (log.withCheckedTags r marks a) hTagged v = keptAtTagVertex r log hKeep v := by
  let tagged := log.withCheckedTags r marks a
  let clean := keptAtTagVertex r log hKeep v
  let new := keptAtTagVertex r tagged hTagged v
  have hKnown := nativeSourceCheckedTags_attempt_computation log marks a v hKeep hTagged
  have hTag (j : Fin 8) : (new.axes j.succ,new.label j.succ) = (clean.axes j.succ,clean.label j.succ) := by
    have hn : (v,j) ∉ Set.range (rspCheckedTagPort r marks) := by
      rintro ⟨i,hi⟩
      let p := nativeSourcePristineCheckedPort r marks i
      have h : p.1.val = v := congrArg Prod.fst hi
      exact p.1.property (h.symm ▸ hv)
    have h := log.withCheckedTags_tag_unchecked r marks a hKeep (v,j) hn
    rw [rspTagPrivateLabel_kept r tagged hTagged,rspTagPrivateLabel_kept r log hKeep] at h
    exact h
  have ha : new.axes = clean.axes := funext fun i => Fin.cases hKnown.2.1 (fun j => congrArg Prod.fst (hTag j)) i
  have hl : new.label = clean.label := funext fun i => Fin.cases hKnown.2.2 (fun j => congrArg Prod.snd (hTag j)) i
  exact rspRetainedPreparation_eq_fields new clean hKnown.1 ha hl

/-- At each pristine site the physical label array used by the
orientation expansion is precisely the verifier's relabeled row. -/
theorem NativeSourceOrientationHistory.labels_checked_row {S : QFHEScheme} {κ L n : ℕ}
    {I : Fin (r*r) → Type*} (x : NativeSourceOrientationHistory S κ L n r I)
    (marks : Finset (RSPTagVertex r)) (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (v : RSPTagVertex r) (hv : v ∉ marks) (j : Fin 9)
    (hTagged : r*r ≤ (x.log.withCheckedTags r marks a).retained.length) :
    let row := keptAtTagVertex r (x.log.withCheckedTags r marks a) hTagged v
    x.labels marks a v j = (row.axes j,row.label j) := by
  intro row
  unfold NativeSourceOrientationHistory.labels
  rw [if_neg hv]
  refine Fin.cases ?_ (fun i => ?_) j
  · have hKnown := nativeSourceCheckedTags_attempt_computation x.log marks a v x.kept hTagged
    exact Prod.ext hKnown.2.1.symm hKnown.2.2.symm
  · rw [Fin.cons_succ,rspTagPrivateLabel_kept r _ hTagged]

private theorem rspAttemptLog_eq_fields (left right : RSPAttemptLog)
    (hCount : (left.attempts,left.tests,left.wins) = (right.attempts,right.tests,right.wins))
    (hKeep : left.retained = right.retained) : left = right := by
  cases left
  cases right
  simp_all only [Prod.mk.injEq]

/-- Identify a resampled original grouped log by its unchanged test
counts, retained physical locations, and the reconstructed row at
each pristine site. -/
theorem NativeSourceOrientationHistory.checkedTags_eq_of_keptRows {S : QFHEScheme} {κ L n : ℕ}
    {I : Fin (r*r) → Type*} (x : NativeSourceOrientationHistory S κ L n r I)
    (marks : Finset (RSPTagVertex r)) (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (log : RSPAttemptLog) (hFull : x.log.retained.length = r*r) (hLength : log.retained.length = r*r)
    (hCounts : (log.attempts,log.tests,log.wins) = (x.log.attempts,x.log.tests,x.log.wins))
    (hMarked : ∀ v ∈ marks, keptAtTagVertex r log hLength.ge v = keptAtTagVertex r x.log x.kept v)
    (hPristine : ∀ v ∉ marks, let row := keptAtTagVertex r log hLength.ge v
      row.attempt = (keptAtTagVertex r x.log x.kept v).attempt ∧ ∀ j, (row.axes j,row.label j) = x.labels marks a v j) :
    log = x.log.withCheckedTags r marks a := by
  let tagged := x.log.withCheckedTags r marks a
  have hLen : tagged.retained.length = r*r := (nativeSourceCheckedTags_retained_length x.log marks a).trans hFull
  have hRows (v : RSPTagVertex r) : keptAtTagVertex r log hLength.ge v = keptAtTagVertex r tagged hLen.ge v := by
    by_cases hv : v ∈ marks
    · exact (hMarked v hv).trans (nativeSourceCheckedTags_marked_row x.log marks a v hv x.kept hLen.ge).symm
    · obtain ⟨hp,hl⟩ := hPristine v hv
      let l := keptAtTagVertex r log hLength.ge v
      let k := keptAtTagVertex r tagged hLen.ge v
      have ha : l.attempt = k.attempt := hp.trans (nativeSourceCheckedTags_attempt_computation x.log marks a v x.kept hLen.ge).1.symm
      have hLabel (j : Fin 9) : (l.axes j,l.label j) = (k.axes j,k.label j) :=
        (hl j).trans (x.labels_checked_row marks a v hv j hLen.ge)
      have hx : l.axes = k.axes := funext fun j => congrArg Prod.fst (hLabel j)
      have hy : l.label = k.label := funext fun j => congrArg Prod.snd (hLabel j)
      exact rspRetainedPreparation_eq_fields l k ha hx hy
  apply rspAttemptLog_eq_fields log tagged hCounts
  apply List.reverse_injective
  apply List.ext_getElem
  · rw [List.length_reverse,List.length_reverse,hLength,hLen]
  · intro i hi hj
    have h : i < r*r := by simpa only [List.length_reverse,hLength] using hi
    let v := (rspTagVertexOrder r).symm ⟨i,h⟩
    have hV : (rspTagVertexOrder r v).val = i := congrArg Fin.val ((rspTagVertexOrder r).apply_symm_apply ⟨i,h⟩)
    have h := hRows v
    simpa only [keptAtTagVertex,List.get_eq_getElem,hV] using h

end QSampVerif.HNTest.NativeLabel
