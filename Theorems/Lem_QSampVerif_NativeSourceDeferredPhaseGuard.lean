import Theorems.Lem_QSampVerif_NativeProtectedHistory

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators

/-- A native source stage writes its own private success predicate into
protected storage. The remaining physical stages may read that storage
while carrying the original unnormalized source amplitude. -/
abbrev NativeGuardedSourceStage (m : ℕ) := Layered m × (Qubits m → Bool)

private theorem nativeSourceGuardedStages_commute {m : ℕ}
    (physical : List (NativeGuardedSourceStage m)) (read : Qubits m → Bool)
    (hRead : ∀ s ∈ physical, ∀ l ∈ s.1, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ x b, read (Function.update x j b) = read x)
    (ψ : QState m) :
    markedHistoryFiber read true (runLayered (physical.flatMap Prod.fst) ψ) =
      runLayered (physical.flatMap Prod.fst) (markedHistoryFiber read true ψ) := by
  apply runLayered_historyFiber read true
  intro l hl
  obtain ⟨s,hs,hLayer⟩ := List.mem_flatMap.mp hl
  exact hRead s hs l hLayer

private theorem sourceGuardedStage_mask_append {m : ℕ} (read : Qubits m → Bool)
    (physical : List (NativeGuardedSourceStage m)) (ψ : QState m) :
    markedHistoryFiber (fun x => physical.all (fun s => s.2 x)) true (markedHistoryFiber read true ψ) =
      markedHistoryFiber (fun x => read x && physical.all (fun s => s.2 x)) true ψ := by
  funext x
  cases hA : read x <;> cases hB : physical.all (fun s => s.2 x) <;> simp [markedHistoryFiber,hA,hB]

/-- One can keep every physical phase outcome and check all success
bits at the terminal readout. On the successful fibers this is exactly
the chronological composition with the corresponding earlier
postselections, including all their actual probability factors. -/
theorem sourceGuardedStages_deferred {m : ℕ} (physical : List (NativeGuardedSourceStage m))
    (hRead : physical.Pairwise fun a b => ∀ l ∈ b.1, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ x c, a.2 (Function.update x j c) = a.2 x)
    (ψ : QState m) :
    markedHistoryFiber (fun x => physical.all (fun s => s.2 x)) true (runLayered (physical.flatMap Prod.fst) ψ) =
      physical.foldl (fun φ stage => markedHistoryFiber stage.2 true (runLayered stage.1 φ)) ψ := by
  induction physical generalizing ψ with
  | nil =>
    funext x
    simp only [List.all_nil,List.foldl_nil,List.flatMap_nil,runLayered,markedHistoryFiber,if_true]
  | cons stage rest ih =>
    obtain ⟨hHead,hTail⟩ := List.pairwise_cons.mp hRead
    have hAppend : runLayered (stage.1++rest.flatMap Prod.fst) ψ =
        runLayered (rest.flatMap Prod.fst) (runLayered stage.1 ψ) := List.foldl_append ..
    rw [List.foldl_cons,← ih hTail,← nativeSourceGuardedStages_commute rest stage.2 hHead,sourceGuardedStage_mask_append]
    simp only [List.flatMap_cons,List.all_cons,hAppend]

/-- Independent fixed choices of auxiliary axes and other packets can
be averaged after the physical comparison. A normalized choice law
keeps the same bound on the absolute experiment gap. -/
theorem normalizedSourcePhaseMixture_norm_le {A : Type*} [Fintype A]
    (w : A → ℝ) (value : A → ℂ) (η : ℝ)
    (hWeight : ∀ a, 0 ≤ w a) (hTotal : ∑ a, w a = 1)
    (hValue : ∀ a, ‖value a‖ ≤ η) :
    ‖∑ a, (w a : ℂ)*value a‖ ≤ η := by
  calc
    _ ≤ ∑ a, ‖(w a : ℂ)*value a‖ := norm_sum_le _ _
    _ ≤ ∑ a, w a*η := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hWeight a)]
      exact mul_le_mul_of_nonneg_left (hValue a) (hWeight a)
    _ = _ := by rw [← Finset.sum_mul,hTotal,one_mul]


end QSampVerif.HNTest.NativeLabel
