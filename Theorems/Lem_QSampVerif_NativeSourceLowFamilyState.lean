import Theorems.Lem_QSampVerif_NativeGroupedWindowSwitch
import Theorems.Lem_QSampVerif_ProtocolNativeGroupedReadout

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement NativeFixedTranscript
open scoped Classical Matrix

/-- The low-order signed source operator retains the original public
records and memory. At every site outside a designated defect set it
uses the ideal preparation, with the original tests and second replies. -/
noncomputable def nativeSourceLowFamilyState (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (windows : RSPKeepWindows)
    (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (d : ℕ) :
    NativeSourcePublicState P.n windows.before.length :=
  let first := nativeOriginalRetainedStep P windows false
  let next := nativeOriginalRetainedStep P windows true
  let ideal (i : Fin windows.before.length) := nativeSourcePublicTransform S κ L first next
    (fun j h => {choose j h with ideal := true}) i.val
  let compose := nativeSourceOriginalWindows P S κ L ρ windows anchor decode request
  ∑ A ∈ (Finset.univ : Finset (Fin windows.before.length)).powerset.filter (fun A => A.card < d),
    ∑ f : ↥A → SourceDefectFamily, (∏ i : ↥A, sourceDefectCoefficient (f i)) •
      compose (fun i => if h : i ∈ A then nativeSourceFamilyTransform S κ L first next choose i.val (f ⟨i,h⟩)
        else ideal i)

/-- Observe the exact same low-order operator for every downstream test.
Each test sees precisely the low term of the original stopped switch. -/
theorem nativeSourceLowFamilyState_observable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (d : ℕ)
    (finish : NativeSourcePublicState P.n windows.before.length →ₗ[ℝ] Y) :
    let K := windows.before.length
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let F := finish.compMultilinearMap (nativeSourceOriginalWindows P S κ L ρ windows anchor decode request)
    let outside (A : Finset (Fin K)) (i : Fin K) :=
      if decide (¬(A.card < d ∨ ∃ j ∈ A, i < j))
      then nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := false}) i.val
      else nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := true}) i.val
    finish (nativeSourceLowFamilyState P S κ L ρ windows anchor decode request choose d) =
      ∑ A ∈ (Finset.univ : Finset (Fin K)).powerset.filter (fun A => A.card < d),
        ∑ f : ↥A → SourceDefectFamily, (∏ i : ↥A, sourceDefectCoefficient (f i)) •
          F (fun i => if h : i ∈ A then nativeSourceFamilyTransform S κ L first next choose i.val (f ⟨i,h⟩)
            else outside A i) := by
  intro K first next F outside
  simp only [nativeSourceLowFamilyState,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro A hA
  have hLow := (Finset.mem_filter.mp hA).2
  simp only [outside,hLow,true_or,not_true_eq_false,decide_false,Bool.false_eq_true,if_false]
  rfl

end QSampVerif.HNTest.NativeLabel
