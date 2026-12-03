import Theorems.Lem_QSampVerif_CCZLoadedResidualHistory
import Theorems.Lem_QSampVerif_CCZLoadedSuffixReplay

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open Distillation
open scoped Matrix Classical MatrixOrder ComplexOrder

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Key (m : ℕ) := Word m × Word m
private abbrev View (m : ℕ → ℕ) (i : ℕ) := Key (m i) × Word (m i)

/-- The actual adaptive ciphertext residual at a prefix of physical read
words and Fourier indices. The prover's operation receives only the raw
prefix, while each hidden Pauli index selects the mathematical residual. -/
noncomputable def physicalRawOuterOperator (m : ℕ → ℕ) (V : ℕ → Type*)
    [∀ k, Fintype (V k)]
    (W : ∀ k, Matrix (Word (m k) × V (k+1)) (V k) ℂ)
    (M : ∀ k, (∀ i : Fin k, Word (m i)) → Matrix (Word (m k) × V (k+1)) (Word (m k) × V (k+1)) ℂ)
    (initial : Matrix (V 0) (V 0) ℂ) :
    (k : ℕ) → (∀ i : Fin k, View m i) → Matrix (V k) (V k) ℂ
  | 0, _ => initial
  | k+1, p =>
    let prior := Fin.init p
    let G := physicalRawOuterOperator m V W M initial k prior
    let J := M k (fun i => (prior i).2) * (W k * G * (W k)ᴴ)
    let cut := p (Fin.last k)
    retainedPauliResidual (keepMeasuredWord J) cut.1 cut.2

theorem physicalRawOuterOperator_snoc (m : ℕ → ℕ) (V : ℕ → Type*) [∀ k, Fintype (V k)]
    (W : ∀ k, Matrix (Word (m k) × V (k+1)) (V k) ℂ)
    (M : ∀ k, (∀ i : Fin k, Word (m i)) → Matrix (Word (m k) × V (k+1)) (Word (m k) × V (k+1)) ℂ)
    (initial : Matrix (V 0) (V 0) ℂ) (k : ℕ) (p : ∀ i : Fin k, View m i) (t : View m k) :
    let G := physicalRawOuterOperator m V W M initial k p
    let J := M k (fun i => (p i).2) * (W k * G * (W k)ᴴ)
    physicalRawOuterOperator m V W M initial (k+1)
      (Fin.snoc (α := fun i : Fin (k+1) => View m i) p t) =
      retainedPauliResidual (keepMeasuredWord J) t.1 t.2 := by
  simp only [physicalRawOuterOperator,Fin.init_snoc,Fin.snoc_last]

private theorem keepMeasuredWord_mul {m : ℕ} {A : Type*} [Fintype A]
    (M J : Matrix (Word m × A) (Word m × A) ℂ) :
    keepMeasuredWord (M * J) = keepMeasuredWord M * J := by
  ext x y
  simp only [keepMeasuredWord,Matrix.of_apply,Matrix.mul_apply]
  split <;> simp

/-- Collective reference bound for the actual interactive ciphertext
schedule, in its original physical coordinates. At most the active
measurement cuts require the exact public reference transport. -/
theorem physicalRawOuterOperator_collective_budget (m : ℕ → ℕ) (V : ℕ → Type*)
    [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    (W : ∀ k, Matrix (Word (m k) × V (k+1)) (V k) ℂ)
    (M : ∀ k, (∀ i : Fin k, Word (m i)) → Matrix (Word (m k) × V (k+1)) (Word (m k) × V (k+1)) ℂ)
    (initial : Matrix (V 0) (V 0) ℂ) (Ω : ∀ k, Matrix (V k) (V k) ℂ) (rounds : ℕ)
    (hW : ∀ k, k < rounds → (W k)ᴴ * W k = 1)
    (hM : ∀ k, k < rounds → ∀ p, IsKrausContraction (M k p))
    (hPos : ∀ k, k < rounds → (Ω (k+1)).PosSemidef)
    (hTransport : ∀ k, k < rounds → W k * Ω k * (W k)ᴴ = extendMeasuredReference (m k) (Ω (k+1))) :
    (∑ h : ∀ i : Fin rounds, View m i, refMass (Ω rounds) (physicalRawOuterOperator m V W M initial rounds h)) ≤
      refMass (Ω 0) initial := by
  let G := physicalRawOuterOperator m V W M initial
  let mass (k : ℕ) (p : ∀ i : Fin k, View m i) := refMass (Ω k) (G k p)
  apply joint_outer_history_budget_dependent (View m) mass rounds
  intro k hk p
  rw [Fintype.sum_prod_type]
  let A := M k (fun i => (p i).2)
  have ha : IsKrausContraction (keepMeasuredWord A) := by
    simpa only [IsKrausContraction,keepMeasuredWord_effect] using hM k hk (fun i => (p i).2)
  simp only [mass,G,physicalRawOuterOperator_snoc,keepMeasuredWord_mul]
  exact outerResidual_joint_reference_transport (W k) (hW k hk) (G k p) (keepMeasuredWord A) ha
    (Ω (k+1)) (hPos k hk) (Ω k) (hTransport k hk)

/-- The chronological tail of original Fourier indices of a complete
raw/Pauli table. -/
def physicalRawOuterMaskTail (m : ℕ → ℕ) (t : ∀ j, View m j) (k : ℕ) :
    (h : ℕ) → FutureUseMasks m k h
  | 0 => ()
  | h+1 => ((t k).1,physicalRawOuterMaskTail m t (k+1) h)

private theorem originalPrefix_snoc (m : ℕ → ℕ) (t : ∀ j, View m j) (k : ℕ) :
    Fin.snoc (α := fun j : Fin (k+1) => View m j) (fun i : Fin k => t i) (t k) =
      fun j : Fin (k+1) => t j := by
  funext j
  induction j using Fin.lastCases with
  | cast i => exact Fin.snoc_castSucc _ _ _
  | last => exact Fin.snoc_last _ _

/-- The forward residual obtained by successively appending raw/Fourier
records is precisely the ciphertext suffix used by the pad-twirled
physical replay at the same final transcript. -/
theorem physicalRawOuterOperator_eq_suffix (m : ℕ → ℕ) (V : ℕ → Type*) [∀ k, Fintype (V k)]
    (W : ∀ k, Matrix (Word (m k) × V (k+1)) (V k) ℂ)
    (M : ∀ k, (∀ i : Fin k, Word (m i)) → Matrix (Word (m k) × V (k+1)) (Word (m k) × V (k+1)) ℂ)
    (initial : Matrix (V 0) (V 0) ℂ) (t : ∀ j, View m j) (k h : ℕ) :
    let G := physicalRawOuterOperator m V W M initial
    let A j := M j (fun i => (t i).2)
    let r j := (t j).2
    loadedSuffixOuter m V W A r k h (physicalRawOuterMaskTail m t k h) (G k (fun i => t i)) =
      G (physicalReadPathEnd k h) (fun i => t i) := by
  dsimp only
  let G := physicalRawOuterOperator m V W M initial
  let A (j : ℕ) := M j (fun i => (t i).2)
  let r (j : ℕ) := (t j).2
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    let J := A k * (W k * G k (fun i => t i) * (W k)ᴴ)
    change loadedSuffixOuter m V W A r (k+1) h (physicalRawOuterMaskTail m t (k+1) h)
      (retainedPauliResidual (keepMeasuredWord J) (t k).1 (t k).2) =
      G (physicalReadPathEnd (k+1) h) (fun i => t i)
    have hStep := physicalRawOuterOperator_snoc m V W M initial k (fun i => t i) (t k)
    rw [originalPrefix_snoc] at hStep
    change G (k+1) (fun i => t i) = retainedPauliResidual (keepMeasuredWord J) (t k).1 (t k).2 at hStep
    rw [← hStep]
    exact ih (k+1)

end QSampVerif.CCZInjection
