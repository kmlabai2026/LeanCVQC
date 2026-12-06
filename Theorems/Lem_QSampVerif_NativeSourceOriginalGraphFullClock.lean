import Theorems.Lem_QSampVerif_NativeSourceOriginalGraphAxisAverage
import Theorems.Lem_QSampVerif_NativeSourceLowGraphReticketOperators

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 11800

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical

/-- On a full retained source schedule, the axis-sampling embedding
uses exactly the clocks of the authenticated graph ticket refill. -/
theorem nativeSourceOriginalGraphAxisClock_full (pick : ℕ → Bool) (K N m : ℕ)
    (hSlot : m ≤ (rspSourceKeepWindows pick K N).before.length) (j : Fin m) :
    let hFit : m ≤ (rspKeptIndices pick K N).length :=
      hSlot.trans (by rw [← (rspSourceKeepWindows_spec pick K N).1,List.length_map])
    let index := finCongr (Nat.min_eq_left hSlot).symm
    (nativeSourceOriginalGraphAxisClock pick K N m (index j)).val =
      originalGraphRetainedAttemptEmbedding pick K N m hFit j := by
  intro hFit e
  rw [nativeSourceOriginalGraphAxisClock_attempt,NativeSourceLowFixedPath.originalGraphRetainedAttemptEmbedding_window]
  have h : (e j).castLE (Nat.min_le_right _ _) = j.castLE hSlot := Fin.ext rfl
  rw [h]

private theorem range_reindex_axisClock {A B : Type*} {N : ℕ} (h : A ≃ B) (e : B ↪ Fin N) :
    Set.range (h.toEmbedding.trans e) = Set.range e := by
  ext j
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨h i,hi⟩
  · rintro ⟨i,rfl⟩
    exact ⟨h.symm i,congrArg e (h.apply_symm_apply i)⟩

/-- Reindexing the active original clock ordinals transports the
active first-axis word and the same complementary attempt coordinates. -/
theorem nativeSourceComputationTicketSplit_symm_reindex {A B : Type*} {N : ℕ}
    (h : A ≃ B) (e : B ↪ Fin N) :
    let E := h.toEmbedding.trans e
    let complement : {j : Fin N // j ∉ Set.range e} ≃ {j : Fin N // j ∉ Set.range E} :=
      Equiv.subtypeEquivRight (fun _ => by rw [range_reindex_axisClock h e])
    ∀ (active : A → Qubits 2) (outside : {j : Fin N // j ∉ Set.range E} → Qubits 2),
    (nativeSourceComputationTicketSplit E).symm (active,outside) =
      (nativeSourceComputationTicketSplit e).symm (active ∘ h.symm,outside ∘ complement) := by
  intro E complement active outside
  let left := (nativeSourceComputationTicketSplit E).symm (active,outside)
  let right := (nativeSourceComputationTicketSplit e).symm (active ∘ h.symm,outside ∘ complement)
  funext i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    have hL : left (E (h.symm j)) = active (h.symm j) := by
      rw [← nativeSourceComputationTicketSplit_at E left (h.symm j)]
      exact congrFun (congrArg Prod.fst ((nativeSourceComputationTicketSplit E).apply_symm_apply (active,outside))) _
    have hR : right (e j) = active (h.symm j) := by
      rw [← nativeSourceComputationTicketSplit_at e right j]
      exact congrFun (congrArg Prod.fst ((nativeSourceComputationTicketSplit e).apply_symm_apply
        (active ∘ h.symm,outside ∘ complement))) _
    have he : E (h.symm j) = e j := congrArg e (h.apply_symm_apply j)
    rw [he] at hL
    exact hL.trans hR.symm
  · let j : {i : Fin N // i ∉ Set.range e} := ⟨i,hi⟩
    have hL : left i = outside (complement j) := by
      change left (complement j).val = _
      rw [← nativeSourceComputationTicketSplit_outside E left (complement j)]
      exact congrFun (congrArg Prod.snd ((nativeSourceComputationTicketSplit E).apply_symm_apply (active,outside))) _
    have hR : right i = outside (complement j) := by
      change right j.val = _
      rw [← nativeSourceComputationTicketSplit_outside e right j]
      exact congrFun (congrArg Prod.snd ((nativeSourceComputationTicketSplit e).apply_symm_apply
        (active ∘ h.symm,outside ∘ complement))) _
    exact hL.trans hR.symm

/-- The two independent original axis means on a full retained graph
prefix use the literal graph ordinals and the same complementary
attempt coins. No normalization changes when the truncation is removed. -/
theorem nativeSourceOriginalGraphAxisAverage_full {Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    (pick : ℕ → Bool) (K N m : ℕ) (hSlot : m ≤ (rspSourceKeepWindows pick K N).before.length)
    (value : (Fin N → Qubits 2) → Y) :
    let I := Fin (min m (rspSourceKeepWindows pick K N).before.length)
    let old := nativeSourceOriginalGraphAxisClock pick K N m
    let relabel : Fin m ≃ I := finCongr (Nat.min_eq_left hSlot).symm
    let clock := relabel.toEmbedding.trans old
    let U := {j : Fin N // j ∉ Set.range old}
    let W := {j : Fin N // j ∉ Set.range clock}
    ((Fintype.card (U → Qubits 2) : ℝ)⁻¹ • ∑ outside : U → Qubits 2,
      (Fintype.card (I → Qubits 2) : ℝ)⁻¹ • ∑ active : I → Qubits 2,
        value ((nativeSourceComputationTicketSplit old).symm (active,outside))) =
    (Fintype.card (W → Qubits 2) : ℝ)⁻¹ • ∑ outside : W → Qubits 2,
      (Fintype.card (Fin m → Qubits 2) : ℝ)⁻¹ • ∑ active : Fin m → Qubits 2,
        value ((nativeSourceComputationTicketSplit clock).symm (active,outside)) := by
  intro I old relabel clock U W
  let complement : U ≃ W := Equiv.subtypeEquivRight (fun _ => by rw [range_reindex_axisClock relabel old])
  let A : (Fin m → Qubits 2) ≃ (I → Qubits 2) := relabel.arrowCongr (Equiv.refl _)
  let B : (W → Qubits 2) ≃ (U → Qubits 2) := complement.symm.arrowCongr (Equiv.refl _)
  have hA := Fintype.card_congr A
  have hB := Fintype.card_congr B
  rw [← hA,← hB]
  apply congrArg (((Fintype.card (W → Qubits 2) : ℝ)⁻¹) • ·)
  let row (outside : U → Qubits 2) := (Fintype.card (Fin m → Qubits 2) : ℝ)⁻¹ • ∑ active : I → Qubits 2,
    value ((nativeSourceComputationTicketSplit old).symm (active,outside))
  refine (B.sum_comp row).symm.trans ?_
  refine Finset.sum_congr rfl fun outside _ => congrArg (((Fintype.card (Fin m → Qubits 2) : ℝ)⁻¹) • ·) ?_
  let cell (active : I → Qubits 2) := value ((nativeSourceComputationTicketSplit old).symm (active,B outside))
  refine (A.sum_comp cell).symm.trans (Finset.sum_congr rfl fun active _ => ?_)
  exact congrArg value (nativeSourceComputationTicketSplit_symm_reindex relabel old active outside).symm

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
