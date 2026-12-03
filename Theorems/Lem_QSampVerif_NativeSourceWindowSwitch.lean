import Theorems.Lem_QSampVerif_NativeSourceSwitchBudget
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

set_option autoImplicit false
set_option maxRecDepth 5700
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- The switched operation at a designated defect is the exact sum of
its 120 signed physical families on the original public records. -/
noncomputable def nativeSourceSwitchedTransform {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (k : ℕ) :
    NativeSourcePublicState n k →ₗ[ℝ] NativeSourcePublicState n (k+1) :=
  ∑ f : SourceDefectFamily, sourceDefectCoefficient f • nativeSourceFamilyTransform S κ L first next choose k f

/-- A single replacement is exactly the ciphertext-hiding residual on
its original incoming public history and live register. -/
theorem nativeSourceDefect_sub_switched {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (k : ℕ) :
    nativeSourcePublicTransform S κ L first next (fun i h => {choose i h with ideal := false}) k -
      nativeSourcePublicTransform S κ L first next (fun i h => {choose i h with ideal := true}) k -
      nativeSourceSwitchedTransform S κ L first next choose k =
      nativeSourceResidualTransform S κ L first next choose k := by
  rw [nativeSourcePublicTransform_sub_eq, nativeSourceSwitchedTransform]
  abel

/-- After switching, expand just the designated sites over the 120
families. The chronological operations at other sites and the fixed
terminal filter are common to all summands. -/
theorem nativeSourceSwitched_selected_families {n K : ℕ} {Y : Type*}
    [AddCommGroup Y] [Module ℝ Y] (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (F : MultilinearMap ℝ (fun i : Fin K => NativeSourcePublicState n i.val →ₗ[ℝ]
      NativeSourcePublicState n (i.val+1)) Y) (A : Finset (Fin K))
    (outside : ∀ i : Fin K, NativeSourcePublicState n i.val →ₗ[ℝ] NativeSourcePublicState n (i.val+1)) :
    F (A.piecewise (fun i => nativeSourceSwitchedTransform S κ L first next choose i.val) outside) =
      ∑ mode : (↥A → SourceDefectFamily), (∏ i : ↥A, sourceDefectCoefficient (mode i)) •
        F (fun i => if h : i ∈ A then nativeSourceFamilyTransform S κ L first next choose i.val (mode ⟨i,h⟩)
          else outside i) := by
  simp only [nativeSourceSwitchedTransform]
  exact multilinear_selected_family_sum F A outside sourceDefectCoefficient
    (fun i f => nativeSourceFamilyTransform S κ L first next choose i.val f)

/-- A forward or reverse family switch in the literal source windows.
For each selected subset the same accepted continuation is used on
both sides. The local hypotheses test one actual residual in its hybrid
context. -/
theorem nativeSourceWindows_familySwitch_abs_le
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (reference : Question 9) (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest)
    (subsets : Finset (Finset (Fin windows.before.length)))
    (realOutside : Finset (Fin windows.before.length) → Fin windows.before.length → Bool)
    (finish : Finset (Fin windows.before.length) → NativeSourcePublicState P.n windows.before.length →ₗ[ℝ] ℝ)
    (cost : Finset (Fin windows.before.length) → Fin windows.before.length → ℝ) :
    let F A := (finish A).compMultilinearMap (nativeSourceOriginalWindows P S κ L ρ windows anchor decode request)
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let choose := nativeWindowChoice reference decode anchor axes
    let R (i : Fin windows.before.length) :=
      nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := false}) i.val
    let I (i : Fin windows.before.length) :=
      nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := true}) i.val
    let Δ (i : Fin windows.before.length) := R i - I i
    let switched (i : Fin windows.before.length) := nativeSourceSwitchedTransform S κ L first next choose i.val
    let outside A (i : Fin windows.before.length) := if realOutside A i then R i else I i
    (∀ A ∈ subsets, ∀ i ∈ A,
      |F A (Function.update (sourceSwitchPrefix (A.piecewise Δ (outside A)) (A.piecewise switched (outside A)) i.val)
        i (nativeSourceResidualTransform S κ L first next choose i.val))| ≤ cost A i) →
    |(∑ A ∈ subsets, F A (A.piecewise Δ (outside A))) -
      ∑ A ∈ subsets, ∑ mode : (↥A → SourceDefectFamily), (∏ i : ↥A, sourceDefectCoefficient (mode i)) •
        F A (fun i => if h : i ∈ A then nativeSourceFamilyTransform S κ L first next choose i.val (mode ⟨i,h⟩)
          else outside A i)| ≤ ∑ A ∈ subsets, ∑ i ∈ A, cost A i := by
  intro F first next choose R I Δ switched outside hLocal
  have hDiff (i : Fin windows.before.length) : Δ i - switched i =
      nativeSourceResidualTransform S κ L first next choose i.val :=
    nativeSourceDefect_sub_switched S κ L first next choose i.val
  rw [← Finset.sum_sub_distrib]
  simp_rw [← nativeSourceSwitched_selected_families S κ L first next choose]
  exact sourceWindowSwitch_abs_le subsets F Δ switched outside cost (fun A hA i hi => by
    rw [hDiff]
    exact hLocal A hA i hi)

end QSampVerif.HNTest.NativeLabel
