import Theorems.Lem_QSampVerif_ProtocolNativeSourceGroupedWindows
import Theorems.Lem_QSampVerif_NativeSourceWindowUniformSwitch

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical

/-- When fewer than the cutoff number of sites were retained, the same
binomial bound holds because the unavailable subset sizes contribute zero. -/
theorem sourceSwitchBudget_low_any (K d : ℕ) (base η : ℝ) :
    (∑ A ∈ (Finset.univ : Finset (Fin K)).powerset.filter (fun A => A.card < d),
      ∑ _ ∈ A, base^(A.card-1) * η) =
      ∑ j ∈ Finset.range d, (K.choose j : ℝ) * (j : ℝ) * base^(j-1) * η := by
  let cutoff := min d (K+1)
  have hSets : (Finset.univ : Finset (Fin K)).powerset.filter (fun A => A.card < d) =
      (Finset.univ : Finset (Fin K)).powerset.filter (fun A => A.card < cutoff) := by
    ext A
    simp only [Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and]
    have hSize : A.card ≤ K := by simpa only [Fintype.card_fin] using Finset.card_le_univ A
    dsimp only [cutoff]
    omega
  rw [hSets,sourceSwitchBudget_low K cutoff (Nat.min_le_right ..) base η]
  apply Finset.sum_subset
  · exact Finset.range_subset_range.mpr (Nat.min_le_left ..)
  · intro j hj hj'
    have hjd := Finset.mem_range.mp hj
    have hjc := fun hc : j < cutoff => hj' (Finset.mem_range.mpr hc)
    have hh : min d (K+1) ≤ j := Nat.le_of_not_gt hjc
    have hjK : K < j := by omega
    simp [Nat.choose_eq_zero_of_lt hjK]

/-- Evaluate the complete physically chronological stopped source
expansion after switching all selected residuals to the finite families.
Only the exact single-residual contexts at selected positions need a
computational bound. -/
theorem nativeSourceOriginalWindows_stopped_forward_abs_le
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (reference : Question 9) (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest)
    (finish : NativeSourcePublicState P.n windows.before.length →ₗ[ℝ] ℝ)
    (d : ℕ) (bound : ℝ) (hBound : 0 ≤ bound) :
    let K := windows.before.length
    let F := finish.compMultilinearMap (nativeSourceOriginalWindows P S κ L ρ windows anchor decode request)
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let choose := nativeWindowChoice reference decode anchor axes
    let R (i : Fin K) := nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := false}) i.val
    let I (i : Fin K) := nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := true}) i.val
    let family (i : Fin K) := nativeSourceFamilyTransform S κ L first next choose i.val
    let residual (i : Fin K) := nativeSourceResidualTransform S κ L first next choose i.val
    let realOutside (A : Finset (Fin K)) (i : Fin K) := decide (¬(A.card < d ∨ ∃ j ∈ A, i < j))
    let outside A (i : Fin K) := if realOutside A i then R i else I i
    let low := (Finset.univ : Finset (Fin K)).powerset.filter (fun A => A.card < d)
    let high := (Finset.univ : Finset (Fin K)).powersetCard d
    let switched (A : Finset (Fin K)) :=
      ∑ modes : (↥A → SourceDefectFamily), (∏ i : ↥A, sourceDefectCoefficient (modes i)) •
        F (fun i => if h : i ∈ A then family i (modes ⟨i,h⟩) else outside A i)
    (∀ A ∈ low ∪ high, ∀ i ∈ A, ∀ mode : ↥(A.erase i) → Bool ⊕ SourceDefectFamily,
      |F (fun j => if h : j ∈ A.erase i then Sum.elim (fun b => if b then R j else I j) (family j) (mode ⟨j,h⟩)
        else Function.update (outside A) i (residual i) j)| ≤ bound) →
    |F R - ((∑ A ∈ low, switched A)+(∑ A ∈ high, switched A))| ≤
      (∑ j ∈ Finset.range d, (K.choose j : ℝ) * (j : ℝ) * (63 : ℝ)^(j-1) * bound) +
      (K.choose d : ℝ) * (d : ℝ) * (63 : ℝ)^(d-1) * bound := by
  intro K F first next choose R I family residual realOutside outside low high switched hResidual
  let Δ (i : Fin K) := R i - I i
  let charge (A : Finset (Fin K)) := ∑ _ ∈ A, (63 : ℝ)^(A.card-1) * bound
  have hDisjoint : Disjoint low high := by
    apply Finset.disjoint_left.mpr
    intro A hA hB
    have hlt := (Finset.mem_filter.mp hA).2
    have he := (Finset.mem_powersetCard.mp hB).2
    omega
  have hLowChoice (A : Finset (Fin K)) (h : A ∈ low) : outside A = I := by
    funext i
    have hlt := (Finset.mem_filter.mp h).2
    simp only [outside,realOutside,hlt,true_or,not_true_eq_false,decide_false,Bool.false_eq_true,if_false]
  have hStoppedChoice (A : Finset (Fin K)) :
      stoppedDefectInput Finset.univ A d R I Δ = A.piecewise Δ (outside A) := by
    funext i
    unfold stoppedDefectInput Finset.piecewise outside realOutside
    simp only [Finset.mem_univ,true_and]
    by_cases hi : i ∈ A
    · simp only [hi,if_pos]
    · by_cases h : A.card < d ∨ ∃ j ∈ A, i < j <;> simp only [hi,if_false,h,not_true_eq_false,not_false_eq_true,
        decide_false,decide_true,Bool.false_eq_true,if_true]
  have hExpanded : F R = (∑ A ∈ low, F (A.piecewise Δ I)) +
      ∑ A ∈ high, F (stoppedDefectInput Finset.univ A d R I Δ) :=
    nativeSourceOriginalWindows_expansion P S κ L ρ windows anchor decode request reference axes finish d
  have hLow : (∑ A ∈ low, F (A.piecewise Δ I)) = ∑ A ∈ low, F (A.piecewise Δ (outside A)) := by
    apply Finset.sum_congr rfl
    intro A hA
    rw [hLowChoice A hA]
  have hHigh : (∑ A ∈ high, F (stoppedDefectInput Finset.univ A d R I Δ)) =
      ∑ A ∈ high, F (A.piecewise Δ (outside A)) := by
    apply Finset.sum_congr rfl
    intro A _
    rw [hStoppedChoice A]
  have hCalls : F R = ∑ A ∈ low ∪ high, F (A.piecewise Δ (outside A)) :=
    hExpanded.trans ((congrArg₂ (·+·) hLow hHigh).trans (Finset.sum_union hDisjoint).symm)
  have hSwitch : |(∑ A ∈ low ∪ high, F (A.piecewise Δ (outside A))) -
      ∑ A ∈ low ∪ high, switched A| ≤ ∑ A ∈ low ∪ high, charge A :=
    nativeSourceWindows_familySwitch_uniform_abs_le P S κ L ρ windows anchor decode request reference axes
      (low ∪ high) realOutside (fun _ => finish) bound hBound hResidual
  rw [← hCalls,Finset.sum_union hDisjoint,Finset.sum_union hDisjoint] at hSwitch
  change _ ≤ (∑ A ∈ low, ∑ _ ∈ A, (63 : ℝ)^(A.card-1)*bound) +
    ∑ A ∈ high, ∑ _ ∈ A, (63 : ℝ)^(A.card-1)*bound at hSwitch
  have hLowBudget := sourceSwitchBudget_low_any K d 63 bound
  have hHighBudget := sourceSwitchBudget_high K d 63 bound
  change (∑ A ∈ low, ∑ _ ∈ A, (63 : ℝ)^(A.card-1)*bound) = _ at hLowBudget
  change (∑ A ∈ high, ∑ _ ∈ A, (63 : ℝ)^(A.card-1)*bound) = _ at hHighBudget
  rw [hLowBudget,hHighBudget] at hSwitch
  exact hSwitch

end QSampVerif.HNTest.NativeLabel
