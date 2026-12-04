import Theorems.Lem_QSampVerif_NativeSourceLowFamilyState
import Theorems.Lem_QSampVerif_NativeSourcePhaseWindowSwitch

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement NativeFixedTranscript
open scoped Classical Matrix
attribute [local irreducible] protocolGroupedSourceEffect nativeSourceOriginalWindows nativeSourceOriginalWindowsComplex

/-- Subtract the signed high part before bounding the ciphertext
switching error. This keeps its sign when averaging the original setup. -/
theorem nativeSourceGroupedStoppedLow_compensated_abs_le
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (reference : Question 9) (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest)
    (V : ClassicalVerifier) (p : RSPPublicSetup) (x later : Str) (width : ℕ)
    (log : List NativeSourcePublicRecord → RSPAttemptLog) (D : QDistinguisher)
    (d : ℕ) (bound : ℝ) (hNonneg : 0 ≤ bound) :
    let N := windows.before.length
    let effect (records : List NativeSourcePublicRecord) := protocolGroupedSourceEffect S p V x P
      (fun s => nativeOutputWord width (some s)) (fun i => D.accept (some (nativeOutputBits width i))) later (log records)
    let finish := nativeSourceHistoryObservable P.n N effect
    let F := finish.compMultilinearMap (nativeSourceOriginalWindows P S κ L ρ windows anchor decode request)
    let F₁ := (nativeSourceHistoryObservableComplex P.n N effect).compMultilinearMap
      (nativeSourceOriginalWindowsComplex P S κ L ρ windows anchor decode request)
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let choose := nativeWindowChoice reference decode anchor axes
    let R (i : Fin N) := nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := false}) i.val
    let I (i : Fin N) := nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := true}) i.val
    let R₁ (i : Fin N) := nativeSourcePublicTransformComplex S κ L first next (fun j h => {choose j h with ideal := false}) i.val
    let I₁ (i : Fin N) := nativeSourcePublicTransformComplex S κ L first next (fun j h => {choose j h with ideal := true}) i.val
    let family (i : Fin N) := nativeSourceFamilyTransform S κ L first next choose i.val
    let phase (i : Fin N) := nativeSourcePolarizedTransformComplex S κ L first next choose i.val
    let residual (i : Fin N) := nativeSourceResidualTransformComplex S κ L first next choose i.val
    let realOutside (A : Finset (Fin N)) (i : Fin N) := decide (¬(A.card < d ∨ ∃ j ∈ A, i < j))
    let outside A (i : Fin N) := if realOutside A i then R i else I i
    let outside₁ A (i : Fin N) := if realOutside A i then R₁ i else I₁ i
    let low := (Finset.univ : Finset (Fin N)).powerset.filter (fun A => A.card < d)
    let high := (Finset.univ : Finset (Fin N)).powersetCard d
    let switched (A : Finset (Fin N)) := ∑ f : ↥A → SourceDefectFamily, (∏ i : ↥A, sourceDefectCoefficient (f i)) •
      F (fun i => if h : i ∈ A then family i (f ⟨i,h⟩) else outside A i)
    let Y := protocolNativeGroupedReadout S p V x P N width later log
      (nativeSourceLowFamilyState P S κ L ρ windows anchor decode request choose d)
    (∀ A ∈ low ∪ high, ∀ i ∈ A, ∀ mode : ↥(A.erase i) → SourcePhysicalPhaseMode,
      ‖F₁ (fun j => if h : j ∈ A.erase i then sourceHybridPhaseTerm (R₁ j) (I₁ j) (phase j) (mode ⟨j,h⟩)
        else Function.update (outside₁ A) i (residual i) j)‖ ≤ bound) →
    |F R - acceptedExpectation D (finiteNativeOutput (nativeOutputBits width) (fun o => (Y o).re)) -
      ∑ A ∈ high, switched A| ≤
      (∑ j ∈ Finset.range d, (N.choose j : ℝ)*(j : ℝ)*(252 : ℝ)^(j-1)*bound) +
        (N.choose d : ℝ)*(d : ℝ)*(252 : ℝ)^(d-1)*bound := by
  intro N effect finish F F₁ first next choose R I R₁ I₁ family phase residual realOutside outside outside₁ low high switched Y hTest
  let charge (A : Finset (Fin N)) := ∑ _ ∈ A, (252 : ℝ)^(A.card-1)*bound
  have hSeparate : Disjoint low high := by
    apply Finset.disjoint_left.mpr
    intro A ha hb
    have hlt := (Finset.mem_filter.mp ha).2
    have he := (Finset.mem_powersetCard.mp hb).2
    omega
  have hLow (A : Finset (Fin N)) (h : A ∈ low) : outside A = I := by
    funext j
    have hlt := (Finset.mem_filter.mp h).2
    simp only [outside,realOutside,hlt,true_or,not_true_eq_false,decide_false,Bool.false_eq_true,if_false]
  have hStopped (A : Finset (Fin N)) :
      stoppedDefectInput Finset.univ A d R I (fun i => R i-I i) = A.piecewise (fun i => R i-I i) (outside A) := by
    funext i
    unfold stoppedDefectInput Finset.piecewise outside realOutside
    simp only [Finset.mem_univ,true_and]
    by_cases h : i ∈ A
    · simp only [h,if_pos]
    · by_cases hr : A.card < d ∨ ∃ j ∈ A, i < j <;>
        simp only [h,hr,if_false,not_true_eq_false,not_false_eq_true,decide_false,decide_true,Bool.false_eq_true,if_true]
  have hExpansion : F R = ∑ A ∈ low ∪ high, F (A.piecewise (fun i => R i-I i) (outside A)) := by
    have h := nativeSourceOriginalWindows_expansion P S κ L ρ windows anchor decode request reference axes finish d
    change F R = (∑ A ∈ low, F (A.piecewise (fun i => R i-I i) I)) +
      ∑ A ∈ high, F (stoppedDefectInput Finset.univ A d R I (fun i => R i-I i)) at h
    have hLeft : (∑ A ∈ low, F (A.piecewise (fun i => R i-I i) I)) =
        ∑ A ∈ low, F (A.piecewise (fun i => R i-I i) (outside A)) :=
      Finset.sum_congr rfl (fun A hA => congrArg (fun T => F (A.piecewise (fun i => R i-I i) T)) (hLow A hA).symm)
    have hRight : (∑ A ∈ high, F (stoppedDefectInput Finset.univ A d R I (fun i => R i-I i))) =
        ∑ A ∈ high, F (A.piecewise (fun i => R i-I i) (outside A)) :=
      Finset.sum_congr rfl (fun A _ => congrArg F (hStopped A))
    exact h.trans ((congrArg₂ (·+·) hLeft hRight).trans (Finset.sum_union hSeparate).symm)
  have hSignal : acceptedExpectation D (finiteNativeOutput (nativeOutputBits width) (fun o => (Y o).re)) = ∑ A ∈ low, switched A := by
    unfold Y
    rw [acceptedExpectation_protocolNativeGroupedReadout S p V x P N width later log _ D]
    exact nativeSourceLowFamilyState_observable P S κ L ρ windows anchor decode request choose d finish
  have hSwitch : |(∑ A ∈ low ∪ high, F (A.piecewise (fun i => R i-I i) (outside A))) -
      ∑ A ∈ low ∪ high, switched A| ≤ ∑ A ∈ low ∪ high, charge A :=
    nativeSourceWindows_familySwitch_phased_abs_le P S κ L ρ windows anchor decode request reference axes
      (low ∪ high) realOutside (fun _ => effect) bound hNonneg hTest
  rw [← hExpansion,Finset.sum_union hSeparate,Finset.sum_union hSeparate] at hSwitch
  have hLowBudget := sourceSwitchBudget_low_any N d 252 bound
  have hHighBudget := sourceSwitchBudget_high N d 252 bound
  change (∑ A ∈ low, charge A) = _ at hLowBudget
  change (∑ A ∈ high, charge A) = _ at hHighBudget
  rw [hLowBudget,hHighBudget] at hSwitch
  rw [hSignal,sub_sub]
  exact hSwitch

/-- The actual grouped terminal test of the original source is close
to the same low-order finite output for every distinguisher, using
the physical phased ciphertext tests and the high-order bound. -/
theorem nativeSourceGroupedStoppedLow_abs_le
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (reference : Question 9) (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest)
    (V : ClassicalVerifier) (p : RSPPublicSetup) (x later : Str) (width : ℕ)
    (log : List NativeSourcePublicRecord → RSPAttemptLog) (D : QDistinguisher)
    (d : ℕ) (bound highBound : ℝ) (hNonneg : 0 ≤ bound) :
    let N := windows.before.length
    let effect (records : List NativeSourcePublicRecord) := protocolGroupedSourceEffect S p V x P
      (fun s => nativeOutputWord width (some s)) (fun i => D.accept (some (nativeOutputBits width i))) later (log records)
    let finish := nativeSourceHistoryObservable P.n N effect
    let F := finish.compMultilinearMap (nativeSourceOriginalWindows P S κ L ρ windows anchor decode request)
    let F₁ := (nativeSourceHistoryObservableComplex P.n N effect).compMultilinearMap
      (nativeSourceOriginalWindowsComplex P S κ L ρ windows anchor decode request)
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let choose := nativeWindowChoice reference decode anchor axes
    let R (i : Fin N) := nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := false}) i.val
    let I (i : Fin N) := nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := true}) i.val
    let R₁ (i : Fin N) := nativeSourcePublicTransformComplex S κ L first next (fun j h => {choose j h with ideal := false}) i.val
    let I₁ (i : Fin N) := nativeSourcePublicTransformComplex S κ L first next (fun j h => {choose j h with ideal := true}) i.val
    let family (i : Fin N) := nativeSourceFamilyTransform S κ L first next choose i.val
    let phase (i : Fin N) := nativeSourcePolarizedTransformComplex S κ L first next choose i.val
    let residual (i : Fin N) := nativeSourceResidualTransformComplex S κ L first next choose i.val
    let realOutside (A : Finset (Fin N)) (i : Fin N) := decide (¬(A.card < d ∨ ∃ j ∈ A, i < j))
    let outside A (i : Fin N) := if realOutside A i then R i else I i
    let outside₁ A (i : Fin N) := if realOutside A i then R₁ i else I₁ i
    let low := (Finset.univ : Finset (Fin N)).powerset.filter (fun A => A.card < d)
    let high := (Finset.univ : Finset (Fin N)).powersetCard d
    let switched (A : Finset (Fin N)) := ∑ f : ↥A → SourceDefectFamily, (∏ i : ↥A, sourceDefectCoefficient (f i)) •
      F (fun i => if h : i ∈ A then family i (f ⟨i,h⟩) else outside A i)
    let Y := protocolNativeGroupedReadout S p V x P N width later log
      (nativeSourceLowFamilyState P S κ L ρ windows anchor decode request choose d)
    (∀ A ∈ low ∪ high, ∀ i ∈ A, ∀ mode : ↥(A.erase i) → SourcePhysicalPhaseMode,
      ‖F₁ (fun j => if h : j ∈ A.erase i then sourceHybridPhaseTerm (R₁ j) (I₁ j) (phase j) (mode ⟨j,h⟩)
        else Function.update (outside₁ A) i (residual i) j)‖ ≤ bound) →
    |∑ A ∈ high, switched A| ≤ highBound →
    |F R - acceptedExpectation D (finiteNativeOutput (nativeOutputBits width) (fun o => (Y o).re))| ≤
      ((∑ j ∈ Finset.range d, (N.choose j : ℝ)*(j : ℝ)*(252 : ℝ)^(j-1)*bound) +
        (N.choose d : ℝ)*(d : ℝ)*(252 : ℝ)^(d-1)*bound)+highBound := by
  intro N effect finish F F₁ first next choose R I R₁ I₁ family phase residual realOutside outside outside₁ low high switched Y hTest hHigh
  have hSwitch := nativeSourceGroupedStoppedLow_compensated_abs_le P S κ L ρ windows anchor decode request reference axes V p x later
    width log D d bound hNonneg hTest
  let compare := F R - acceptedExpectation D (finiteNativeOutput (nativeOutputBits width) (fun o => (Y o).re))
  let highPart := ∑ A ∈ high, switched A
  change |compare| ≤ _
  rw [show compare = (compare-highPart)+highPart by ring]
  exact (abs_add_le _ _).trans (add_le_add hSwitch hHigh)

/-- Average the switching error and retain the signed high contribution
on the same original setup distribution. -/
theorem nativeSourceCompensatedAverage_abs_le {T : Type*} [Fintype T]
    (weight actual model high budget : T → ℝ) (hWeight : ∀ t, 0 ≤ weight t)
    (H : ℝ) (hSwitch : ∀ t, |actual t - model t - high t| ≤ budget t)
    (hHigh : |∑ t, weight t * high t| ≤ H) :
    |∑ t, weight t * (actual t - model t)| ≤ (∑ t, weight t * budget t) + H := by
  have hSplit : (∑ t, weight t * (actual t - model t)) =
      (∑ t, weight t * (actual t - model t - high t)) + ∑ t, weight t * high t := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [hSplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ hHigh)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [abs_mul,abs_of_nonneg (hWeight t)]
  exact mul_le_mul_of_nonneg_left (hSwitch t) (hWeight t)

end QSampVerif.HNTest.NativeLabel
