import Theorems.Lem_QSampVerif_NativeSourcePristineLabelSum
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourcePrefix
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyAverage

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 11600

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

noncomputable section

/-- The original graph uses the first source addresses in chronological
order. The free first replies split at the end of this prefix, keeping
marked replies in the separate original raw record. -/
def nativeSourceOriginalGraphPristineAnswerEquiv {r m : ℕ} [NeZero r] (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r)) :
    let addr := nativeSourceGraphPrefixAddresses hFit
    (NativeSourcePristineSite r marks → Bool) ≃
      ({i : Fin m // addr (.inl i) ∉ marks} → Bool) × ({j : Fin (r*r-m) // addr (.inr j) ∉ marks} → Bool) := by
  intro addr
  let source := addr.subtypeEquivOfSubtype (p := fun v => v ∉ marks)
  let split := source.symm.trans (Equiv.subtypeSum (p := fun v => addr v ∉ marks))
  exact (Equiv.arrowCongr split (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

theorem nativeSourceOriginalGraphPristineAnswerEquiv_active {r m : ℕ} [NeZero r]
    (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r)) (word : NativeSourcePristineSite r marks → Bool)
    (i : {i : Fin m // nativeSourceGraphPrefixAddresses hFit (.inl i) ∉ marks}) :
    (nativeSourceOriginalGraphPristineAnswerEquiv hFit marks word).1 i =
      word ⟨nativeSourceGraphPrefixAddresses hFit (.inl i.val),i.property⟩ := rfl

theorem nativeSourceOriginalGraphPristineAnswerEquiv_unused {r m : ℕ} [NeZero r]
    (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r)) (word : NativeSourcePristineSite r marks → Bool)
    (i : {i : Fin (r*r-m) // nativeSourceGraphPrefixAddresses hFit (.inr i) ∉ marks}) :
    (nativeSourceOriginalGraphPristineAnswerEquiv hFit marks word).2 i =
      word ⟨nativeSourceGraphPrefixAddresses hFit (.inr i.val),i.property⟩ := rfl

/-- Each raw source cell averages its active pristine answers and the
unused pristine answers using independent original uniform words. -/
theorem nativeSourceOriginalGraphPristineAnswer_average {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    {r m : ℕ} [NeZero r] (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r))
    (read : (NativeSourcePristineSite r marks → Bool) → Y) :
    let addr := nativeSourceGraphPrefixAddresses hFit
    let E := nativeSourceOriginalGraphPristineAnswerEquiv hFit marks
    let A := {i : Fin m // addr (.inl i) ∉ marks} → Bool
    let U := {i : Fin (r*r-m) // addr (.inr i) ∉ marks} → Bool
    (Fintype.card (NativeSourcePristineSite r marks → Bool) : ℂ)⁻¹ • ∑ word, read word =
      (Fintype.card A : ℂ)⁻¹ • ∑ active : A,
        (Fintype.card U : ℂ)⁻¹ • ∑ unused : U, read (E.symm (active,unused)) := by
  intro addr E A U
  exact nativeMBQCUniform_reindex_split E read (fun a u => read (E.symm (a,u))) (fun _ _ => rfl)

/-- The marked replies inside and beyond the original graph prefix
partition the specified source defects. -/
theorem nativeSourceOriginalGraphMarkedReplies_card {r m : ℕ} [NeZero r]
    (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r)) :
    let addr := nativeSourceGraphPrefixAddresses hFit
    let active := Finset.univ.filter (fun i : Fin m => addr (.inl i) ∈ marks)
    let unused := Finset.univ.filter (fun i : Fin (r*r-m) => addr (.inr i) ∈ marks)
    active.card + unused.card = marks.card := by
  intro addr active unused
  let E := addr.subtypeEquivOfSubtype (p := fun v => v ∈ marks)
  let F := Equiv.subtypeSum (p := fun v => addr v ∈ marks)
  let L : ↥active ≃ {i : Fin m // addr (.inl i) ∈ marks} :=
    Equiv.subtypeEquivRight fun i => by simp only [active,Finset.mem_filter,Finset.mem_univ,true_and]
  let R : ↥unused ≃ {i : Fin (r*r-m) // addr (.inr i) ∈ marks} :=
    Equiv.subtypeEquivRight fun i => by simp only [unused,Finset.mem_filter,Finset.mem_univ,true_and]
  have h := Fintype.card_congr ((L.sumCongr R).trans (F.symm.trans E))
  simpa only [Fintype.card_sum,Fintype.card_coe] using h

end

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
