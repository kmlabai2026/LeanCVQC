import Theorems.Lem_QSampVerif_CCZNativeLoadedBudget
import Theorems.Lem_QSampVerif_DistillationDependentOuterSchedule

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open Distillation
open scoped Matrix Kronecker MatrixOrder ComplexOrder

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Key (m : ℕ) := Word m × Word m
private abbrev CutView (m : ℕ → ℕ) (i : ℕ) := Key (m i) × Word (m i)

/-- The physical preparation of loaded ciphertext, viewed with an unchanged
entangled auxiliary system. This uses no private key, decoded refinement,
or permutation information. -/
noncomputable def loadedCutTransport {m : ℕ} {A L S : Type*} [DecidableEq S]
    (W : Matrix (Word m × L) A ℂ) : Matrix (Word m × (L × S)) (A × S) ℂ :=
  (W ⊗ₖ (1 : Matrix S S ℂ)).submatrix (Equiv.prodAssoc (Word m) L S).symm id

/-- The exact ciphertext residual for a complete prefix of Pauli labels and
original raw reports. The attack reads the raw prefix, while the internal
Pauli indices occur only in the Fourier coefficients of the proof. -/
noncomputable def loadedRawOuterOperator {S : Type*} [Fintype S] [DecidableEq S]
    (m : ℕ → ℕ) (L : ℕ → Type*) [∀ k, Fintype (L k)]
    (W : ∀ k, (∀ i : Fin k, Word (m i)) → Matrix (Word (m k) × L (k+1)) (L k) ℂ)
    (M : ∀ k, (∀ i : Fin k, Word (m i)) →
      Matrix (Word (m k) × (L (k+1) × S)) (Word (m k) × (L (k+1) × S)) ℂ)
    (initial : Matrix (L 0 × S) (L 0 × S) ℂ) :
    (k : ℕ) → (∀ i : Fin k, CutView m i) → Matrix (L k × S) (L k × S) ℂ
  | 0, _ => initial
  | k + 1, p =>
      let prior := Fin.init p
      let T := loadedCutTransport (S := S) (W k (fun i => (prior i).2))
      let G := loadedRawOuterOperator m L W M initial k prior
      let J := M k (fun i => (prior i).2) * (T * G * Tᴴ)
      let cut := p (Fin.last k)
      retainedPauliResidual (keepMeasuredWord J) cut.1 cut.2

/-- At every step the actual prepared circuit and the retained raw history
determine the same ciphertext Fourier factor used in the mass bound. -/
theorem loadedRawOuterOperator_snoc {S : Type*} [Fintype S] [DecidableEq S]
    (m : ℕ → ℕ) (L : ℕ → Type*) [∀ k, Fintype (L k)]
    (W : ∀ k, (∀ i : Fin k, Word (m i)) → Matrix (Word (m k) × L (k+1)) (L k) ℂ)
    (M : ∀ k, (∀ i : Fin k, Word (m i)) →
      Matrix (Word (m k) × (L (k+1) × S)) (Word (m k) × (L (k+1) × S)) ℂ)
    (initial : Matrix (L 0 × S) (L 0 × S) ℂ)
    (k : ℕ) (p : ∀ i : Fin k, CutView m i) (t : CutView m k) :
    let T := loadedCutTransport (S := S) (W k (fun i => (p i).2))
    let G := loadedRawOuterOperator m L W M initial k p
    let J := M k (fun i => (p i).2) * (T * G * Tᴴ)
    loadedRawOuterOperator m L W M initial (k+1)
      (Fin.snoc (α := fun i : Fin (k+1) => CutView m i) p t) =
      retainedPauliResidual (keepMeasuredWord J) t.1 t.2 := by
  simp only [loadedRawOuterOperator, Fin.init_snoc, Fin.snoc_last]

/-- The actual retained raw/Pauli residuals over the entire loaded schedule
share a single reference-mass budget, even for different word widths. -/
theorem loadedRawOuterOperator_collective_budget {S : Type*}
    [Fintype S] [DecidableEq S]
    (m : ℕ → ℕ) (L : ℕ → Type*) [∀ k, Fintype (L k)] [∀ k, DecidableEq (L k)]
    (W : ∀ k, (∀ i : Fin k, Word (m i)) → Matrix (Word (m k) × L (k+1)) (L k) ℂ)
    (hW : ∀ k r, (W k r)ᴴ * W k r = 1 ∧ W k r * (W k r)ᴴ = 1)
    (M : ∀ k, (∀ i : Fin k, Word (m i)) →
      Matrix (Word (m k) × (L (k+1) × S)) (Word (m k) × (L (k+1) × S)) ℂ)
    (hM : ∀ k r, IsKrausContraction (M k r))
    (initial : Matrix (L 0 × S) (L 0 × S) ℂ)
    (Ω : Matrix S S ℂ) (hΩ : ∀ k, (liveReference (L (k+1)) Ω).PosSemidef)
    (rounds : ℕ) :
    (∑ h : ∀ i : Fin rounds, CutView m i,
      refMass (liveReference (L rounds) Ω) (loadedRawOuterOperator m L W M initial rounds h)) ≤
      refMass (liveReference (L 0) Ω) initial := by
  let G := loadedRawOuterOperator m L W M initial
  let w (k : ℕ) (p : ∀ i : Fin k, CutView m i) := refMass (liveReference (L k) Ω) (G k p)
  apply joint_outer_history_budget_dependent (CutView m) w rounds
  intro k _ p
  rw [Fintype.sum_prod_type]
  simp only [w, G, loadedRawOuterOperator_snoc]
  let raw := fun i => (p i).2
  let A := M k raw
  let T := loadedCutTransport (S := S) (W k raw)
  have hA : IsKrausContraction (keepMeasuredWord A) := by
    simpa only [IsKrausContraction, keepMeasuredWord_effect] using hM k raw
  have bound := loadedRound_referenceBudget (W k raw) (hW k raw) Ω (hΩ k) (G k p) (keepMeasuredWord A) hA
  change (∑ q : Key (m k), ∑ r : Word (m k), refMass (liveReference (L (k+1)) Ω)
    (retainedPauliResidual (keepMeasuredWord (A *
      (T * G k p * Tᴴ))) q r)) ≤
      refMass (liveReference (L k) Ω) (G k p)
  have copy_mul (J : Matrix (Word (m k) × (L (k+1) × S)) (Word (m k) × (L (k+1) × S)) ℂ) :
      keepMeasuredWord (A * J) = keepMeasuredWord A * J := by
    ext x y
    simp only [keepMeasuredWord, Matrix.of_apply, Matrix.mul_apply]
    split <;> simp
  simp_rw [copy_mul]
  exact bound

end QSampVerif.CCZInjection
