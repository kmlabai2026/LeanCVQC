import Theorems.Lem_QSampVerif_DistillationCorrelatedTree
import Theorems.Lem_QSampVerif_DistillationTrapZero

set_option autoImplicit false
namespace QSampVerif.Distillation
open QAlgorithms CSS PauliBinary
open scoped Matrix MatrixOrder ComplexOrder

private abbrev Word (n : ℕ) := Fin n → ZMod 2

private def trapTripleEquiv (n : ℕ) : Word n × (Word n × Word n) ≃ Word (3 * n) where
  toFun t := trapJoin ![t.1,t.2.1,t.2.2]
  invFun x := (trapBlock x 0, trapBlock x 1, trapBlock x 2)
  left_inv := by intro t; simp
  right_inv x := by
    funext j
    obtain ⟨⟨r,k⟩,rfl⟩ := finProdFinEquiv.surjective j
    fin_cases r <;> simp [trapJoin, trapBlock]

private theorem plusTrapWeight (n : ℕ) : (∑ _ : Word n, ‖plusTrapAmplitude n‖ ^ 2) = 1 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, plusTrapAmplitude,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
  rw [← pow_mul, mul_comm n 2, pow_mul, inv_pow, hs, ← mul_pow,
    mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]

theorem trapZeroPlaintext_normalized (v : ℕ) (π : Equiv.Perm (Fin (3 * 7 ^ v))) :
    vectorWeight (trapZeroPlaintextAmplitudes v π) = 1 := by
  have hData : (∑ x : Word (7 ^ v), ‖(logicalState v false).ofLp (bitsOfZMod x)‖ ^ 2) = 1 := by
    have he := EuclideanSpace.norm_sq_eq (logicalState v false)
    rw [logicalState_norm, one_pow, ← Equiv.sum_comp (bitsEquiv (7 ^ v))] at he
    exact he.symm
  unfold vectorWeight trapZeroPlaintextAmplitudes
  simp only [Function.comp_apply]
  change (∑ x, ‖trapZeroAmplitudes v ((trapUnpermute π).toEquiv x)‖ ^ 2) = 1
  rw [Equiv.sum_comp (trapUnpermute π).toEquiv (fun x => ‖trapZeroAmplitudes v x‖ ^ 2),
    ← Equiv.sum_comp (trapTripleEquiv (7 ^ v)) (fun x => ‖trapZeroAmplitudes v x‖ ^ 2)]
  simp only [Fintype.sum_prod_type]
  have hAmp (a b c : Word (7 ^ v)) :
      trapZeroAmplitudes v (trapTripleEquiv (7 ^ v) (a,b,c)) =
        (logicalState v false).ofLp (bitsOfZMod a) * (if b = 0 then 1 else 0) * plusTrapAmplitude (7 ^ v) := by
    simp [trapZeroAmplitudes, trapTripleEquiv]
  simp only [hAmp, norm_mul, mul_pow]
  simp_rw [← Finset.mul_sum, plusTrapWeight, mul_one]
  simp_rw [apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_one, norm_zero, one_pow,
    zero_pow (show (2 : ℕ) ≠ 0 by decide), ← Finset.mul_sum, Fintype.sum_ite_eq', mul_one]
  exact hData

/-- The raw accepted physical branch with the paper's decoded trap predicates. -/
noncomputable def acceptedTrapZero {v : ℕ} (π : Equiv.Perm (Fin (3 * 7 ^ v)))
    (ψ : (Fin 4 → Word (3 * 7 ^ v)) → ℂ)
    (u : Word (3 * 7 ^ v)) (r : Fin 3 → Word (3 * 7 ^ v)) : ℂ :=
  open Classical in
  if trapZeroAcceptZ v (trapUnpermute π (r 0)) ∧
      trapZeroAcceptX v (trapUnpermute π (r 1)) ∧
      trapZeroAcceptZ v (trapUnpermute π (r 2)) then
    binaryWalsh (fun y => ψ (Fin.cons u (Function.update r 1 y))) (r 1)
  else 0

/-- The CSS acceptance block used in the tree is exactly the strict decoded trap
acceptance block under the shared permutation. -/
theorem acceptedTrapZero_eq {v : ℕ} (π : Equiv.Perm (Fin (3 * 7 ^ v)))
    (ψ : (Fin 4 → Word (3 * 7 ^ v)) → ℂ)
    (u : Word (3 * 7 ^ v)) (r : Fin 3 → Word (3 * 7 ^ v)) :
    acceptedTrapZero π ψ u r = acceptedPhysicalCSS (trapZeroPlaintextSpace v π) ψ u r := by
  classical
  unfold acceptedTrapZero acceptedPhysicalCSS
  simp only [trapZeroPlaintextAcceptZ_iff, trapZeroPlaintextAcceptX_iff]

open Classical in
/-- The accepted tree for trap-encoded zeros under a fixed outer ciphertext history.
Its common Pauli byproduct depends on the fixed fault support and outer history. -/
theorem trapZero_correlated_tree_density {v h : ℕ} {α : Type*} [Fintype α]
    (π : Equiv.Perm (Fin (3 * 7 ^ v))) (H : CSSOuterTree (3 * 7 ^ v) h)
    (hLeaves : H.supportTree.badLeafCount < 2 ^ h) (K : α → LeafOperators (3 * 7 ^ v) h)
    (hKraus : (∑ a, (H.jointOperator (K a))ᴴ * H.jointOperator (K a)) ≤ 1) :
    let V := trapZeroPlaintextSpace v π
    let s := logicalNormalization v * plusTrapAmplitude (7 ^ v)
    let T := fun a => H.instantiate (trapZeroPlaintextAmplitudes v π) (K a)
    let kept := cssWithPauli V s H.rootReplacement.1 H.rootReplacement.2
    let mass := ∑ a, treeMass V s (T a)
    (∀ u u', (∑ a, ∑ r : TreeReports (3 * 7 ^ v) h,
      rawTreeRoot V s (T a) r u * star (rawTreeRoot V s (T a) r u')) =
      (kept u * star (kept u')) * (mass : ℂ)) ∧ 0 ≤ mass ∧ mass ≤ 1 := by
  dsimp only
  let V := trapZeroPlaintextSpace v π
  let s := logicalNormalization v * plusTrapAmplitude (7 ^ v)
  have hNorm : vectorWeight (cssAmplitudes V s) = 1 :=
    (congrArg vectorWeight (trapZeroPlaintextAmplitudes_css v π)).symm.trans
      (trapZeroPlaintext_normalized v π)
  have hs : s ≠ 0 := by
    intro hz
    simp [hz, vectorWeight, cssAmplitudes] at hNorm
  exact (trapZeroPlaintextAmplitudes_css v π).symm ▸
    H.correlated_density_below_threshold V s hs hNorm hLeaves K hKraus

end QSampVerif.Distillation
