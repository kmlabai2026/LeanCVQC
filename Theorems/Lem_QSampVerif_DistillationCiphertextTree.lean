import Theorems.Lem_QSampVerif_DistillationCorrelatedTree
import Theorems.Lem_QSampVerif_DistillationRetainedReport
import Mathlib.LinearAlgebra.Matrix.RowCol

set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix MatrixOrder ComplexOrder

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Pad (n : ℕ) := Word n × Word n

private theorem add_self {n : ℕ} (x : Word n) : x + x = 0 := by
  funext j
  exact (by decide : ∀ b : ZMod 2, b + b = 0) (x j)

private theorem sign_norm {b : ZMod 2} : ‖PauliBinary.sign b‖ = 1 := by
  obtain h | h := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) b
  all_goals simp [h]

private theorem sign_star {b : ZMod 2} : star (PauliBinary.sign b) = PauliBinary.sign b := by
  obtain h | h := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) b
  all_goals simp [h]

private theorem sign_sq {b : ZMod 2} : PauliBinary.sign b * PauliBinary.sign b = 1 := by
  rw [← PauliBinary.sign_add, (by decide : ∀ b : ZMod 2, b + b = 0) b]
  simp

/-- A binary (XZ) mask on the survivor, acting trivially on its auxiliary register. -/
def rootPad {n : ℕ} {S : Type*} (p : Pad n) (ψ : Word n × S → ℂ) (x : Word n × S) : ℂ :=
  PauliBinary.sign (p.2 ⬝ᵥ (x.1 + p.1)) * ψ (x.1 + p.1, x.2)

private theorem rootPad_weight {n : ℕ} {S : Type*} [Fintype S] (p : Pad n) (ψ : Word n × S → ℂ) :
    (∑ x, ‖rootPad p ψ x‖ ^ 2) = ∑ x, ‖ψ x‖ ^ 2 := by
  simp only [rootPad, norm_mul, sign_norm, one_mul]
  exact Equiv.sum_comp ((Equiv.addRight p.1).prodCongr (Equiv.refl S)) (fun x => ‖ψ x‖ ^ 2)

/-- Absorb a fixed, key-independent Pauli byproduct into the ciphertext residual map. -/
def residualWithRootPauli {n : ℕ} {S B : Type*} (A : Matrix B (Word n × S) ℂ) (p : Pad n) :
    Matrix B (Word n × S) ℂ :=
  Matrix.of fun b x => A b (x.1 + p.1, x.2) * PauliBinary.sign (p.2 ⬝ᵥ x.1)

private theorem residualWithRootPauli_apply {n : ℕ} {S B : Type*} [Fintype S]
    (A : Matrix B (Word n × S) ℂ) (p : Pad n) (ψ : Word n × S → ℂ) :
    residualWithRootPauli A p *ᵥ ψ = A *ᵥ rootPad p ψ := by
  funext b
  have he := Equiv.sum_comp ((Equiv.addRight p.1).prodCongr (Equiv.refl S))
    (fun x => A b x * rootPad p ψ x)
  unfold Matrix.mulVec dotProduct
  rw [← he]
  apply Finset.sum_congr rfl
  intro x _
  change _ = A b (x.1 + p.1, x.2) * rootPad p ψ (x.1 + p.1, x.2)
  simp [residualWithRootPauli, rootPad, add_assoc, add_self, mul_assoc]

theorem residualWithRootPauli_contract {n : ℕ} {S B : Type*} [Fintype S] [Fintype B]
    (A : Matrix B (Word n × S) ℂ) (p : Pad n)
    (hA : ∀ ψ, (∑ b, ‖(A *ᵥ ψ) b‖ ^ 2) ≤ ∑ x, ‖ψ x‖ ^ 2) (ψ : Word n × S → ℂ) :
    (∑ b, ‖(residualWithRootPauli A p *ᵥ ψ) b‖ ^ 2) ≤ ∑ x, ‖ψ x‖ ^ 2 := by
  rw [residualWithRootPauli_apply, ← rootPad_weight p ψ]
  exact hA (rootPad p ψ)

private theorem rootPad_commute {n : ℕ} {S : Type*} (q p : Pad n) (ψ : Word n × S → ℂ) :
    rootPad p (rootPad q ψ) = padCharacter q p • rootPad q (rootPad p ψ) := by
  funext x
  have hArg : (x.1 + p.1 + q.1) = x.1 + q.1 + p.1 := by abel
  simp only [rootPad, padCharacter, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
    ← PauliBinary.sign_add, hArg, dotProduct_add]
  congr 2
  have hp : p.2 ⬝ᵥ q.1 = q.1 ⬝ᵥ p.2 := dotProduct_comm _ _
  rw [← hp]
  ring_nf
  simp [show (2 : ZMod 2) = 0 by decide]

private theorem rootPad_css {n : ℕ} {S : Type*} (V : AddSubgroup (Word n)) (s : ℂ)
    (q : Pad n) (aux : S → ℂ) :
    rootPad q (fun x : Word n × S => cssAmplitudes V s x.1 * aux x.2) =
      fun x : Word n × S => cssWithPauli V s q.1 q.2 x.1 * aux x.2 := by
  funext x
  simp [rootPad, cssWithPauli, mul_assoc]

private theorem dyad_mulVec {A B : Type*} [Fintype A] (L : Matrix B A ℂ) (x : A → ℂ) :
    Matrix.vecMulVec (L *ᵥ x) (star (L *ᵥ x)) = L * Matrix.vecMulVec x (star x) * Lᴴ := by
  rw [Matrix.vecMulVec_eq Unit, Matrix.vecMulVec_eq Unit, ← Matrix.conjTranspose_replicateCol,
    ← Matrix.conjTranspose_replicateCol, Matrix.replicateCol_mulVec,
    Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem rootPad_density_map {n : ℕ} {R S B : Type*} [Fintype R] [Fintype S]
    (A : Matrix B (Word n × S) ℂ) (p : Pad n) (aux : S → ℂ) (μ : R → Word n → ℂ)
    (kept : Word n → ℂ) (mass : ℂ)
    (h : ∀ u u', (∑ r, μ r u * star (μ r u')) = (kept u * star (kept u')) * mass) :
    let out := fun r => A *ᵥ rootPad p (fun x => μ r x.1 * aux x.2)
    let target := A *ᵥ rootPad p (fun x => kept x.1 * aux x.2)
    (∑ r, Matrix.vecMulVec (out r) (star (out r))) =
      mass • Matrix.vecMulVec target (star target) := by
  dsimp only
  let embed := fun (ψ : Word n → ℂ) => rootPad p (fun x => ψ x.1 * aux x.2)
  have hEmbed : (∑ r, Matrix.vecMulVec (embed (μ r)) (star (embed (μ r)))) =
      mass • Matrix.vecMulVec (embed kept) (star (embed kept)) := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, smul_eq_mul,
      embed, rootPad, star_mul]
    calc
      _ = (∑ r, μ r (x.1 + p.1) * star (μ r (y.1 + p.1))) *
          (PauliBinary.sign (p.2 ⬝ᵥ (x.1 + p.1)) * aux x.2 *
            star (PauliBinary.sign (p.2 ⬝ᵥ (y.1 + p.1)) * aux y.2)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro r _
        rw [star_mul]
        ring
      _ = _ := by rw [h]; rw [star_mul]; ring
  change (∑ r, Matrix.vecMulVec (A *ᵥ embed (μ r)) (star (A *ᵥ embed (μ r)))) = _
  simp only [dyad_mulVec, ← Matrix.sum_mul, ← Matrix.mul_sum, hEmbed, Matrix.mul_smul, Matrix.smul_mul]
  rfl

open Classical in
/-- For every surviving pad key, the full correlated plaintext density can be passed
through an arbitrary common ciphertext map and retained auxiliary register. The
fixed byproduct is absorbed into a single key-independent residual map. -/
theorem CSSOuterTree.correlated_ciphertext_density_below_threshold {n h : ℕ}
    {α S B : Type*} [Fintype α] [Fintype S] [Fintype B]
    (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0) (hNorm : vectorWeight (cssAmplitudes V s) = 1)
    (H : CSSOuterTree n h) (hLeaves : H.supportTree.badLeafCount < 2 ^ h)
    (K : α → LeafOperators n h)
    (hKraus : (∑ a, (H.jointOperator (K a))ᴴ * H.jointOperator (K a)) ≤ 1)
    (A : Matrix B (Word n × S) ℂ)
    (hA : ∀ ψ, (∑ b, ‖(A *ᵥ ψ) b‖ ^ 2) ≤ ∑ x, ‖ψ x‖ ^ 2) (aux : S → ℂ) :
    let T := fun a => H.instantiate (cssAmplitudes V s) (K a)
    let mass := ∑ a, treeMass V s (T a)
    let Aout := residualWithRootPauli A H.rootReplacement
    (∀ ψ, (∑ b, ‖(Aout *ᵥ ψ) b‖ ^ 2) ≤ ∑ x, ‖ψ x‖ ^ 2) ∧ 0 ≤ mass ∧ mass ≤ 1 ∧
      ∀ p : Pad n,
        let out := fun a r => A *ᵥ rootPad p (fun x => rawTreeRoot V s (T a) r x.1 * aux x.2)
        let target := Aout *ᵥ rootPad p (fun x => cssAmplitudes V s x.1 * aux x.2)
        (∑ a, ∑ r : TreeReports n h, Matrix.vecMulVec (out a r) (star (out a r))) =
          (mass : ℂ) • Matrix.vecMulVec target (star target) := by
  dsimp only
  let T := fun a => H.instantiate (cssAmplitudes V s) (K a)
  let mass := ∑ a, treeMass V s (T a)
  let kept := cssWithPauli V s H.rootReplacement.1 H.rootReplacement.2
  obtain ⟨hD, hMass0, hMass1⟩ := H.correlated_density_below_threshold V s hs hNorm hLeaves K hKraus
  refine ⟨residualWithRootPauli_contract A H.rootReplacement hA, hMass0, hMass1, fun p => ?_⟩
  let μ := fun r : α × TreeReports n h => rawTreeRoot V s (T r.1) r.2
  have h : ∀ u u', (∑ r, μ r u * star (μ r u')) = (kept u * star (kept u')) * (mass : ℂ) := by
    intro u u'
    rw [Fintype.sum_prod_type]
    exact hD u u'
  have hMap := rootPad_density_map A p aux μ kept (mass : ℂ) h
  dsimp only [kept, μ] at hMap
  rw [Fintype.sum_prod_type] at hMap
  rw [← rootPad_css, rootPad_commute, Matrix.mulVec_smul, ← residualWithRootPauli_apply] at hMap
  rw [hMap]
  congr 1
  ext b b'
  let z := residualWithRootPauli A H.rootReplacement *ᵥ
    rootPad p (fun x => cssAmplitudes V s x.1 * aux x.2)
  let σ := PauliBinary.sign (H.rootReplacement.2 ⬝ᵥ p.1 + H.rootReplacement.1 ⬝ᵥ p.2)
  change (σ * z b) * star (σ * z b') = z b * star (z b')
  rw [star_mul, sign_star]
  calc
    _ = (σ * σ) * (z b * star (z b')) := by ring
    _ = _ := by rw [sign_sq, one_mul]

end QSampVerif.Distillation
