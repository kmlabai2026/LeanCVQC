import Theorems.Lem_QSampVerif_NativeSourceStoppedChronology
import Theorems.Lem_QSampVerif_NativeSourcePublicGrouping
import Mathlib.LinearAlgebra.Finsupp.LSum

set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 950000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

abbrev NativeSourcePublicState (n k : ℕ) :=
  List NativeSourcePublicRecord →₀ Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ

/-- Read the actual packets and raw replies from a refined native
history. Each next request can depend on exactly the record it observes. -/
def nativeSourcePublicHistory {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) :
    (k : ℕ) → NativeSourceHistory S κ L first k → List NativeSourcePublicRecord
  | 0, _ => []
  | k+1, (h,p) =>
    let prior := nativeSourcePublicHistory S κ L first choose k h
    prior ++ [nativeSourcePublicRecord S κ L (first k) (choose k prior) p]

/-- The original native source instrument on finitely supported,
observable histories. All internal coins are traced out before they
could affect the next request. -/
noncomputable def nativeSourcePublicTransform {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (k : ℕ) :
    NativeSourcePublicState n k →ₗ[ℝ] NativeSourcePublicState n (k+1) :=
  Finsupp.lsum ℝ fun history =>
    ∑ r ∈ nativeSourcePublicSupport S κ L (first k) (choose k history),
      (Finsupp.lsingle (history ++ [r])).comp
        (nativeSourcePublicBranch S κ L (first k) (next k) (choose k history) r)

theorem nativeSourcePublicTransform_single {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (k : ℕ)
    (history : List NativeSourcePublicRecord)
    (ρ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :
    nativeSourcePublicTransform S κ L first next choose k (Finsupp.single history ρ) =
      ∑ p : Qubits 9 × NativePreparationRecord S κ L (first k),
        let K := (nativeCompleteSourceCall S κ L (first k) (next k) (choose k history)).op p
        Finsupp.single (history ++ [nativeSourcePublicRecord S κ L (first k) (choose k history) p])
          (K*ρ*Kᴴ) := by
  unfold nativeSourcePublicTransform
  rw [Finsupp.lsum_single]
  simp only [LinearMap.sum_apply,LinearMap.comp_apply]
  exact nativeSourcePublicBranch_fold S κ L (first k) (next k) (choose k history) ρ
    (fun r => Finsupp.lsingle (history ++ [r]))

/-- Compose the public native source instruments at their literal
chronological widths. -/
noncomputable def nativeSourcePublicChronologicalApply (n : ℕ) (ρ : Matrix (Qubits n) (Qubits n) ℂ) (k : ℕ) :
    MultilinearMap ℝ
      (fun i : Fin k => NativeSourcePublicState n i.val →ₗ[ℝ] NativeSourcePublicState n (i.val+1))
      (NativeSourcePublicState n k) :=
  @dependentChronologicalApply (NativeSourcePublicState n)
    (fun i => inferInstanceAs (AddCommGroup (NativeSourcePublicState n i)))
    (fun i => inferInstanceAs (Module ℝ (NativeSourcePublicState n i))) (Finsupp.single [] ρ) k

/-- The growing public-block chronology is exactly the original native
physical execution with its private branch records grouped by what the
continuation observes. -/
theorem nativeSourcePublicChronologicalApply_eq {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) (k : ℕ) :
    let observe := nativeSourcePublicHistory S κ L first choose
    let choose' (j : ℕ) (h : NativeSourceHistory S κ L first j) := choose j (observe j h)
    let M := nativeSourceChronology S κ L first next choose' k
    nativeSourcePublicChronologicalApply n ρ k
      (fun i => nativeSourcePublicTransform S κ L first next choose i.val) =
      ∑ h : NativeSourceHistory S κ L first k, Finsupp.single (observe k h) (M.op h * ρ * (M.op h)ᴴ) := by
  induction k with
  | zero =>
    intro observe choose' M
    change Finsupp.single [] ρ = ∑ _ : Unit, Finsupp.single [] ((1 : Matrix (Qubits n) (Qubits n) ℂ) * ρ *
      (1 : Matrix (Qubits n) (Qubits n) ℂ)ᴴ)
    simp
  | succ k ih =>
    intro observe choose' M
    unfold nativeSourcePublicChronologicalApply
    rw [dependentChronologicalApply_succ]
    change nativeSourcePublicTransform S κ L first next choose k
      (nativeSourcePublicChronologicalApply n ρ k (fun i => nativeSourcePublicTransform S κ L first next choose i.val)) = _
    rw [ih,map_sum]
    change _ = ∑ pair : NativeSourceHistory S κ L first k × (Qubits 9 × NativePreparationRecord S κ L (first k)),
      Finsupp.single (observe (k+1) pair) (M.op pair * ρ * (M.op pair)ᴴ)
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro h _
    rw [nativeSourcePublicTransform_single]
    apply Finset.sum_congr rfl
    intro p _
    let K := (nativeCompleteSourceCall S κ L (first k) (next k) (choose k (observe k h))).op p
    let C := (nativeSourceChronology S κ L first next choose' k).op h
    change Finsupp.single (observe (k+1) (h,p)) (K * (C*ρ*Cᴴ) * Kᴴ) =
      Finsupp.single (observe (k+1) (h,p)) ((K*C)*ρ*(K*C)ᴴ)
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- The exact stopped low/high expansion is valid on the real physical
chronology using only observable records. The terminal map may be the
entire adaptive remainder of the verifier-prover interaction. -/
theorem nativeSourcePublicChronology_low_add_high {n : ℕ} {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (S : QFHEScheme) (κ L : ℕ) (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (real ideal : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) (k d : ℕ) (finish : NativeSourcePublicState n k →ₗ[ℝ] Y) :
    let F := finish.compMultilinearMap (nativeSourcePublicChronologicalApply n ρ k)
    let R (i : Fin k) := nativeSourcePublicTransform S κ L first next real i.val
    let I (i : Fin k) := nativeSourcePublicTransform S κ L first next ideal i.val
    let Δ (i : Fin k) := R i - I i
    let observe := nativeSourcePublicHistory S κ L first real
    let M := nativeSourceChronology S κ L first next (fun j h => real j (observe j h)) k
    finish (∑ h : NativeSourceHistory S κ L first k, Finsupp.single (observe k h) (M.op h * ρ * (M.op h)ᴴ)) =
      (∑ A ∈ Finset.univ.powerset.filter (fun A => A.card < d), F (A.piecewise Δ I)) +
        ∑ A ∈ Finset.univ.powersetCard d, F (stoppedDefectInput Finset.univ A d R I Δ) := by
  intro F R I Δ observe M
  rw [← nativeSourcePublicChronologicalApply_eq S κ L first next real ρ k]
  change F R = _
  have h := multilinear_low_add_stopped_high F Finset.univ d R I Δ (fun i _ => by dsimp only [Δ]; abel)
  simpa only [Finset.piecewise_univ] using h

end QSampVerif.HNTest.NativeLabel
