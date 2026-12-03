import Theorems.Lem_QSampVerif_CCZNativePlacedFirstDirect
import Theorems.Lem_QSampVerif_FactorizableInputMass
import Theorems.Lem_QSampVerif_InstrumentFourier

set_option autoImplicit false

namespace QSampVerif.CCZInjection
open Distillation

open scoped Matrix Classical MatrixOrder ComplexOrder

universe u

private abbrev Word (m : ℕ) := Fin m → ZMod 2

/-- Squared norm of a pure physical branch, before any normalization or
discard of its retained private coordinates. -/
noncomputable def nativePlainMass {A : Type*} [Fintype A] (ψ : A → ℂ) : ℝ :=
  ∑ a, ‖ψ a‖^2

/-- Appending normalized resources and applying their joint unitary can
be represented by a rectangular isometry in a loaded cut. Its entire
working and retained-reference mass is preserved. -/
theorem nativePlainMass_isometry {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (U : Matrix B A ℂ) (hU : Uᴴ * U = 1) (ψ : A → ℂ) :
    nativePlainMass (U *ᵥ ψ) = nativePlainMass ψ := by
  unfold nativePlainMass
  rw [← refMass_ket, refMass, Matrix.trace_mul_cycle]
  rw [hU, Matrix.one_mul]
  have hTrace := refMass_ket ψ (1 : Matrix A A ℂ)
  unfold refMass at hTrace
  simpa only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mulVec] using hTrace

/-- Physical contractions, including a selected outcome of an instrument,
can only decrease the retained plaintext norm. -/
theorem nativePlainMass_contraction {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (U : Matrix B A ℂ) (hU : Uᴴ * U ≤ 1) (ψ : A → ℂ) :
    nativePlainMass (U *ᵥ ψ) ≤ nativePlainMass ψ := by
  let ρ := Matrix.vecMulVec ψ (star ψ)
  have hEffect : (∑ _ : Unit, Uᴴ * U) ≤ 1 := by simpa using hU
  have h := referenceMass_family_le ρ (Matrix.posSemidef_vecMulVec_self_star ψ) (fun _ : Unit => U) hEffect
  have hTrace : ρ.trace.re = nativePlainMass ψ := by
    have he := refMass_ket ψ (1 : Matrix A A ℂ)
    unfold refMass nativePlainMass at *
    simpa only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mulVec] using he
  rw [hTrace] at h
  simpa [ρ, refMass_ket, nativePlainMass] using h

/-- A fixed mask merely permutes the complete physical word rows. Their
total probability equals the branch mass before reading the word. -/
theorem nativePlainMass_rows {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] {m : ℕ}
    (U : Matrix (Word m × B) A ℂ) (ψ : A → ℂ) (q : Word m) :
    (∑ w : Word m, nativePlainMass (measuredWordSlice (w+q) *ᵥ (U *ᵥ ψ))) = nativePlainMass (U *ᵥ ψ) := by
  let h (w : Word m) := nativePlainMass (measuredWordSlice w *ᵥ (U *ᵥ ψ))
  change (∑ w, h ((Equiv.addRight q) w)) = _
  rw [Equiv.sum_comp]
  unfold h nativePlainMass
  simp only [nativeMeasuredWordSlice_mulVec]
  exact (Fintype.sum_prod_type (fun p : Word m × B => ‖(U *ᵥ ψ) p‖^2)).symm

/-- A complete adaptive plaintext suffix. At one cut the physical
preparation may append a normalized fresh gadget, and each saved word
chooses rejection or a physical frame and a later schedule. -/
def NativePlainPlan (m : ℕ → ℕ) (V : ℕ → Type u) (k : ℕ) : ℕ → Type u
  | 0 => PUnit
  | h+1 => Matrix (Word (m k) × V (k+1)) (V k) ℂ ×
      (Word (m k) → Option (Matrix (V (k+1)) (V (k+1)) ℂ × NativePlainPlan m V (k+1) h))

/-- The successive physical preparations and accepted output frames of
the adaptive schedule do not increase norm. Rejected words need no continuation. -/
def nativePlainPlanBounded (m : ℕ → ℕ) (V : ℕ → Type u)
    [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)] :
    (k h : ℕ) → NativePlainPlan m V k h → Prop
  | _, 0, _ => True
  | k, h+1, P => P.1ᴴ * P.1 ≤ 1 ∧ ∀ w : Word (m k),
    match P.2 w with
    | none => True
    | some ⟨F,Q⟩ => Fᴴ * F ≤ 1 ∧ nativePlainPlanBounded m V (k+1) h Q

/-- The total accepted plaintext mass at fixed physical flip masks.
The saved unshifted word drives the controller. The actual shifted
word determines the quantum branch. The terminal effect can use the
entire surviving state after earlier adaptive choices. -/
noncomputable def nativePlainPlanMass (m : ℕ → ℕ) (V : ℕ → Type u)
    [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    (effect : ∀ k, (V k → ℂ) → ℝ) (mask : ∀ k, Word (m k)) :
    (k h : ℕ) → NativePlainPlan m V k h → (V k → ℂ) → ℝ
  | k, 0, _, ψ => effect k ψ
  | k, h+1, P, ψ =>
    ∑ w : Word (m k),
      match P.2 w with
      | none => 0
      | some ⟨F,Q⟩ => nativePlainPlanMass m V effect mask (k+1) h Q
          (F *ᵥ (measuredWordSlice (w + mask k) *ᵥ (P.1 *ᵥ ψ)))

/-- The entire accepted adaptive under-pad suffix is trace-nonincreasing
for every fixed flip-mask table. The bound retains arbitrary entangled
reference amplitudes and requires no support restriction on the masks. -/
theorem nativePlainPlanMass_le (m : ℕ → ℕ) (V : ℕ → Type u)
    [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    (effect : ∀ k, (V k → ℂ) → ℝ) (mask : ∀ k, Word (m k))
    (hEffect : ∀ k ψ, effect k ψ ≤ nativePlainMass ψ)
    (k h : ℕ) (P : NativePlainPlan m V k h) (hP : nativePlainPlanBounded m V k h P) (ψ : V k → ℂ) :
    nativePlainPlanMass m V effect mask k h P ψ ≤ nativePlainMass ψ := by
  induction h generalizing k with
  | zero => exact hEffect k ψ
  | succ h ih =>
    rw [nativePlainPlanBounded] at hP
    apply le_trans ?_ (nativePlainMass_contraction P.1 hP.1 ψ)
    rw [nativePlainPlanMass, ← nativePlainMass_rows P.1 ψ (mask k)]
    apply Finset.sum_le_sum
    intro w _
    have hp := hP.2 w
    cases hW : P.2 w with
    | none =>
      unfold nativePlainMass
      exact Finset.sum_nonneg fun x _ => sq_nonneg _
    | some node =>
      obtain ⟨F,Q⟩ := node
      rw [hW] at hp
      let a := measuredWordSlice (w + mask k) *ᵥ (P.1 *ᵥ ψ)
      change nativePlainPlanMass m V effect mask (k+1) h Q (F *ᵥ a) ≤ nativePlainMass a
      exact (ih (k+1) Q hp.2 (F *ᵥ a)).trans (nativePlainMass_contraction F hp.1 a)

end QSampVerif.CCZInjection
