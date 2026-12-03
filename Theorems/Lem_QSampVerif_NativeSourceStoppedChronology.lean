import Theorems.Lem_QSampVerif_HNNativeSourceChronology
import Theorems.Lem_QSampVerif_StoppedDefect
import Mathlib.LinearAlgebra.Multilinear.Curry

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace QSampVerif

section DependentChronology

variable (V : ℕ → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]

/-- Chronological application is multilinear in the independently
supplied linear calls, including when the retained register grows. -/
noncomputable def dependentChronologicalApply (initial : V 0) :
    (k : ℕ) → MultilinearMap ℝ (fun i : Fin k => V i.val →ₗ[ℝ] V (i.val+1)) (V k)
  | 0 => MultilinearMap.constOfIsEmpty ℝ _ initial
  | k+1 => (LinearMap.applyₗ.compMultilinearMap (dependentChronologicalApply initial k)).uncurryRight

theorem dependentChronologicalApply_succ (initial : V 0) (k : ℕ)
    (K : ∀ i : Fin (k+1), V i.val →ₗ[ℝ] V (i.val+1)) :
    dependentChronologicalApply V initial (k+1) K =
      K (Fin.last k) (dependentChronologicalApply V initial k (fun i => K i.castSucc)) := rfl

end DependentChronology

namespace HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

/-- A classical block for each original raw and retained-label history
keeps adaptive requests separate, with the corresponding live density. -/
abbrev NativeSourceHistoryDensity {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : (i : ℕ) → RoundStep (nativeSourceWidth n i)) (k : ℕ) :=
  NativeSourceHistory S κ L first k → Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ

/-- The next original physical source operation on each retained
history. Its quantum part is the actual rectangular Kraus matrix,
and every preceding record remains available to the next request. -/
noncomputable def nativeSourceHistoryTransform {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : (i : ℕ) → NativeSourceHistory S κ L first i → NativeSourceChoice) (k : ℕ) :
    NativeSourceHistoryDensity S κ L first k →ₗ[ℝ] NativeSourceHistoryDensity S κ L first (k+1) where
  toFun ρ p := let M := (nativeCompleteSourceCall S κ L (first k) (next k) (choose k p.1)).op p.2
    M * ρ p.1 * Mᴴ
  map_add' ρ τ := by
    funext p
    simp only [Pi.add_apply,Matrix.mul_add,Matrix.add_mul]
  map_smul' c ρ := by
    funext p
    simp only [RingHom.id_apply,Pi.smul_apply,Matrix.mul_smul,Matrix.smul_mul]

/-- Chronological application on the original native record blocks. -/
noncomputable def nativeSourceChronologicalApply {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : (i : ℕ) → RoundStep (nativeSourceWidth n i)) (ρ : Matrix (Qubits n) (Qubits n) ℂ) (k : ℕ) :
    MultilinearMap ℝ (fun i : Fin k =>
      NativeSourceHistoryDensity S κ L first i.val →ₗ[ℝ] NativeSourceHistoryDensity S κ L first (i.val+1))
      (NativeSourceHistoryDensity S κ L first k) :=
  @dependentChronologicalApply (NativeSourceHistoryDensity S κ L first)
    (fun i => inferInstanceAs (AddCommGroup (NativeSourceHistoryDensity S κ L first i)))
    (fun i => inferInstanceAs (Module ℝ (NativeSourceHistoryDensity S κ L first i))) (fun _ => ρ) k

/-- The chronological multilinear evaluation reproduces each native
physical branch including its underlying raw and private labels,
without summing or renormalizing either one. -/
theorem nativeSourceHistoryTransform_apply_all {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : (i : ℕ) → NativeSourceHistory S κ L first i → NativeSourceChoice)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) (k : ℕ) :
    let transform (i : Fin k) := nativeSourceHistoryTransform S κ L first next choose i.val
    let M := nativeSourceChronology S κ L first next choose k
    nativeSourceChronologicalApply S κ L first ρ k transform = fun h => M.op h * ρ * (M.op h)ᴴ := by
  induction k with
  | zero =>
    intro transform M
    funext h
    change ρ = (1 : Matrix (Qubits n) (Qubits n) ℂ) * ρ * (1 : Matrix (Qubits n) (Qubits n) ℂ)ᴴ
    simp
  | succ k ih =>
    intro transform M
    unfold nativeSourceChronologicalApply
    rw [dependentChronologicalApply_succ]
    change nativeSourceHistoryTransform S κ L first next choose k
      (nativeSourceChronologicalApply S κ L first ρ k (fun i => nativeSourceHistoryTransform S κ L first next choose i.val)) = _
    rw [ih]
    funext h
    let P := (nativeCompleteSourceCall S κ L (first k) (next k) (choose k h.1)).op h.2
    let M₀ := (nativeSourceChronology S κ L first next choose k).op h.1
    change P * (M₀ * ρ * M₀ᴴ) * Pᴴ = (P*M₀) * ρ * (P*M₀)ᴴ
    simp only [Matrix.mul_assoc,Matrix.conjTranspose_mul]

/-- The accepted physical source chronology has the paper's stopped
low/high expansion on its actual growing native memory. The final
linear map can read the complete chronological record and run a
record-dependent physical continuation. -/
theorem nativeSourceChronology_low_add_high {n : ℕ} {T : Type*} [AddCommGroup T] [Module ℝ T]
    (S : QFHEScheme) (κ L : ℕ) (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (real ideal : (i : ℕ) → NativeSourceHistory S κ L first i → NativeSourceChoice)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) (k budget : ℕ)
    (finish : NativeSourceHistoryDensity S κ L first k →ₗ[ℝ] T) :
    let F := finish.compMultilinearMap (nativeSourceChronologicalApply S κ L first ρ k)
    let realCall (i : Fin k) := nativeSourceHistoryTransform S κ L first next real i.val
    let idealCall (i : Fin k) := nativeSourceHistoryTransform S κ L first next ideal i.val
    let defect (i : Fin k) := realCall i - idealCall i
    let realInstrument := nativeSourceChronology S κ L first next real k
    finish (fun h => realInstrument.op h * ρ * (realInstrument.op h)ᴴ) =
      (∑ A ∈ Finset.univ.powerset.filter (fun A => A.card < budget), F (A.piecewise defect idealCall)) +
      ∑ A ∈ Finset.univ.powersetCard budget, F (stoppedDefectInput Finset.univ A budget realCall idealCall defect) := by
  intro F realCall idealCall defect realInstrument
  rw [← nativeSourceHistoryTransform_apply_all S κ L first next real ρ k]
  change F realCall = _
  have h := multilinear_low_add_stopped_high F Finset.univ budget realCall idealCall defect
    (fun i _ => by dsimp only [defect]; abel)
  simpa only [Finset.piecewise_univ] using h

end HNTest.NativeLabel

end QSampVerif
