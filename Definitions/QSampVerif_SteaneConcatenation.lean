import Definitions.QSampVerif_SteaneBase

/-!
# Binary check spaces for concatenated Steane codes

The inner checks constrain each block to the inner binary dual. The outer
checks constrain the seven block parities. The dual has the same block
constraints and the outer dual condition on parities. This gives a recursive
syndrome test and an exact formula for the minimum weight of an odd dual word.
-/

set_option autoImplicit false

namespace QSampVerif.Steane

open QAlgorithms
open scoped Matrix

private def ones {n : ℕ} : Fin n → ZMod 2 := fun _ => 1

private def parity {n : ℕ} (x : Fin n → ZMod 2) : ZMod 2 := ∑ i, x i

private lemma dot_ones_eq_parity {n : ℕ} (x : Fin n → ZMod 2) : x ⬝ᵥ ones = parity x := by
  simp [ones, parity, dotProduct]

private lemma ones_dot_eq_parity {n : ℕ} (x : Fin n → ZMod 2) : ones ⬝ᵥ x = parity x := by
  rw [dotProduct_comm, dot_ones_eq_parity]

private lemma parity_add {n : ℕ} (x y : Fin n → ZMod 2) :
    parity (x + y) = parity x + parity y := by
  simp [parity, Finset.sum_add_distrib]

private lemma parity_smul {n : ℕ} (a : ZMod 2) (x : Fin n → ZMod 2) :
    parity (a • x) = a * parity x := by
  simp [parity, Finset.mul_sum]

private lemma parity_zero {n : ℕ} : parity (0 : Fin n → ZMod 2) = 0 := by simp [parity]

/-- Restrict a word to one of its seven consecutive blocks. -/
def block {n : ℕ} (x : Fin (7 * n) → ZMod 2) (i : Fin 7) : Fin n → ZMod 2 :=
  fun j => x (finProdFinEquiv (i, j))

private def pack {n : ℕ} (x : Fin 7 → Fin n → ZMod 2) : Fin (7 * n) → ZMod 2 :=
  fun j => x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

@[simp] private lemma block_pack {n : ℕ} (x : Fin 7 → Fin n → ZMod 2) (i : Fin 7) :
    block (pack x) i = x i := by
  ext j
  simp [block, pack]

/-- The seven logical parities of a word grouped into its inner blocks. -/
def blockParity {n : ℕ} (x : Fin (7 * n) → ZMod 2) : Fin 7 → ZMod 2 :=
  fun i => parity (block x i)

private lemma dot_blocks {n : ℕ} (x y : Fin (7 * n) → ZMod 2) :
    x ⬝ᵥ y = ∑ i, block x i ⬝ᵥ block y i := by
  rw [dotProduct, ← Equiv.sum_comp (finProdFinEquiv : Fin 7 × Fin n ≃ _)
    (fun j : Fin (7 * n) => x j * y j), Fintype.sum_prod_type]
  rfl

private lemma parity_blocks {n : ℕ} (x : Fin (7 * n) → ZMod 2) :
    parity x = parity (blockParity x) := by
  rw [← dot_ones_eq_parity, dot_blocks]
  exact Finset.sum_congr rfl fun i _ => dot_ones_eq_parity (block x i)

/-- One round of Steane concatenation. Each inner block must pass the inner checks, and
its logical parity participates in the seven-bit Steane check space. -/
def concatCheck {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Fin (7 * n) → ZMod 2) where
  carrier := {x | (∀ i : Fin 7, block x i ∈ binDual C) ∧ blockParity x ∈ checkSpace}
  zero_mem' := by
    change (∀ _ : Fin 7, (0 : Fin n → ZMod 2) ∈ binDual C) ∧
      (fun _ : Fin 7 => parity (0 : Fin n → ZMod 2)) ∈ checkSpace
    simp only [parity_zero]
    exact ⟨fun _ => (binDual C).zero_mem, checkSpace.zero_mem⟩
  add_mem' := by
    rintro x y ⟨hx, hpx⟩ ⟨hy, hpy⟩
    change (∀ i : Fin 7, block x i + block y i ∈ binDual C) ∧
      (fun i : Fin 7 => parity (block x i + block y i)) ∈ checkSpace
    simp only [parity_add]
    exact ⟨fun i => (binDual C).add_mem (hx i) (hy i), checkSpace.add_mem hpx hpy⟩
  smul_mem' := by
    rintro a x ⟨hx, hpx⟩
    change (∀ i : Fin 7, a • block x i ∈ binDual C) ∧
      (fun i : Fin 7 => parity (a • block x i)) ∈ checkSpace
    simp only [parity_smul]
    exact ⟨fun i => (binDual C).smul_mem a (hx i), checkSpace.smul_mem a hpx⟩

private def HasParityDescription {n : ℕ}
    (C : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  ∀ x, x ∈ C ↔ x ∈ binDual C ∧ parity x = 0

private lemma ones_mem_binDual {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hC : HasParityDescription C) : ones ∈ binDual C := by
  intro u hu
  rw [dot_ones_eq_parity]
  exact ((hC u).1 hu).2

private lemma dot_dual_eq {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hC : HasParityDescription C) (hOdd : parity (ones : Fin n → ZMod 2) = 1)
    {x y : Fin n → ZMod 2} (hx : x ∈ binDual C) (hy : y ∈ binDual C) :
    x ⬝ᵥ y = parity x * parity y := by
  have hOne := ones_mem_binDual hC
  have hPart : x - parity x • ones ∈ C := by
    apply (hC _).2
    refine ⟨(binDual C).sub_mem hx ((binDual C).smul_mem _ hOne), ?_⟩
    rw [sub_eq_add_neg, ← neg_smul, parity_add, parity_smul, hOdd, mul_one, add_neg_cancel]
  have hDot := hy _ hPart
  rwa [sub_dotProduct, smul_dotProduct, ones_dot_eq_parity, smul_eq_mul, sub_eq_zero] at hDot

private lemma mem_binDual_concatCheck_iff {n : ℕ}
    {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (hC : HasParityDescription C)
    (hOdd : parity (ones : Fin n → ZMod 2) = 1) (x : Fin (7 * n) → ZMod 2) :
    x ∈ binDual (concatCheck C) ↔
      (∀ i : Fin 7, block x i ∈ binDual C) ∧ blockParity x ∈ binDual checkSpace := by
  have hOne := ones_mem_binDual hC
  constructor
  · intro hx
    have hInner (i : Fin 7) : block x i ∈ binDual C := by
      intro c hc
      let y := pack (Pi.single i c)
      have hBlock (j : Fin 7) : block y j = if j = i then c else 0 := by
        simp [y, Pi.single_apply]
      have hy : y ∈ concatCheck C := by
        change (∀ j, block y j ∈ binDual C) ∧ blockParity y ∈ checkSpace
        constructor
        · intro j
          rw [hBlock]
          split_ifs
          · exact ((hC c).1 hc).1
          · exact (binDual C).zero_mem
        · have hp : blockParity y = 0 := by
            ext j
            simp only [blockParity, hBlock, Pi.zero_apply]
            split_ifs
            · exact ((hC c).1 hc).2
            · exact parity_zero
          rw [hp]
          exact checkSpace.zero_mem
      have h := hx y hy
      rw [dot_blocks, Finset.sum_eq_single i] at h
      · simpa [hBlock] using h
      · intro j _ hji
        simp [hBlock, hji]
      · simp
    refine ⟨hInner, ?_⟩
    intro a ha
    let y := pack (fun i => a i • (ones : Fin n → ZMod 2))
    have hBlock (i : Fin 7) : block y i = a i • ones := block_pack _ _
    have hy : y ∈ concatCheck C := by
      change (∀ i, block y i ∈ binDual C) ∧ blockParity y ∈ checkSpace
      have hp : blockParity y = a := by
        ext i
        simp [blockParity, hBlock, parity_smul, hOdd]
      exact ⟨fun i => hBlock i ▸ (binDual C).smul_mem (a i) hOne, hp ▸ ha⟩
    have h := hx y hy
    rw [dot_blocks] at h
    simp_rw [hBlock, smul_dotProduct, ones_dot_eq_parity, smul_eq_mul] at h
    exact h
  · rintro ⟨hx, hpx⟩ y hy
    change (∀ i, block y i ∈ binDual C) ∧ blockParity y ∈ checkSpace at hy
    rw [dot_blocks]
    simp_rw [dot_dual_eq hC hOdd (hy.1 _) (hx _)]
    exact hpx (blockParity y) hy.2

private lemma concatCheck_parity {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hC : HasParityDescription C) (hOdd : parity (ones : Fin n → ZMod 2) = 1) :
    HasParityDescription (concatCheck C) := by
  intro x
  change ((∀ i, block x i ∈ binDual C) ∧ blockParity x ∈ checkSpace) ↔ _
  rw [mem_checkSpace_iff, mem_binDual_concatCheck_iff hC hOdd, parity_blocks]
  rw [show transversalWord ⬝ᵥ blockParity x = parity (blockParity x) from ones_dot_eq_parity _]
  exact and_assoc.symm

private lemma weight_blocks {n : ℕ} (x : Fin (7 * n) → ZMod 2) :
    binaryWeight x = ∑ i, binaryWeight (block x i) := by
  simp only [binaryWeight, Finset.card_filter]
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 7 × Fin n ≃ _)
    (fun j : Fin (7 * n) => if x j ≠ 0 then 1 else 0), Fintype.sum_prod_type]
  rfl

private lemma weight_mul_eq_sum {ι : Type*} [Fintype ι] (x : ι → ZMod 2) (d : ℕ) :
    binaryWeight x * d = ∑ i, if x i ≠ 0 then d else 0 := by
  simp [Finset.sum_ite, binaryWeight]

private lemma binary_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

private def LogicalWeight {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (d : ℕ) : Prop :=
  IsLeast {w | ∃ x ∈ binDual C, x ∉ C ∧ binaryWeight x = w} d

private lemma concatCheck_weight {n d : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hC : HasParityDescription C) (hOdd : parity (ones : Fin n → ZMod 2) = 1)
    (hWeight : LogicalWeight C d) : LogicalWeight (concatCheck C) (3 * d) := by
  constructor
  · obtain ⟨z, hz, hzNot, hzWeight⟩ := hWeight.1
    have hzParity : parity z = 1 := by
      rcases binary_cases (parity z) with h | h
      · exact (hzNot ((hC z).2 ⟨hz, h⟩)).elim
      · exact h
    let x := pack (fun i => minimalLogicalWord i • z)
    have hxBlock (i : Fin 7) : block x i = minimalLogicalWord i • z := block_pack _ _
    have hxParity : blockParity x = minimalLogicalWord := by
      ext i
      simp [blockParity, hxBlock, parity_smul, hzParity]
    have hx : x ∈ binDual (concatCheck C) := by
      apply (mem_binDual_concatCheck_iff hC hOdd x).2
      exact ⟨fun i => hxBlock i ▸ (binDual C).smul_mem _ hz,
        hxParity ▸ minimalLogicalWord_mem_binDual⟩
    refine ⟨x, hx, ?_, ?_⟩
    · intro hxCheck
      change (∀ i, block x i ∈ binDual C) ∧ blockParity x ∈ checkSpace at hxCheck
      exact minimalLogicalWord_not_mem_checkSpace (hxParity ▸ hxCheck.2)
    · rw [weight_blocks]
      have hi (i : Fin 7) : binaryWeight (block x i) = if minimalLogicalWord i ≠ 0 then d else 0 := by
        rw [hxBlock i]
        rcases binary_cases (minimalLogicalWord i) with h | h
        · simp [h, binaryWeight]
        · simp [h, hzWeight]
      simp_rw [hi]
      rw [← weight_mul_eq_sum, binaryWeight_minimalLogicalWord]
  · rintro w ⟨x, hx, hxNot, rfl⟩
    have hxDual := (mem_binDual_concatCheck_iff hC hOdd x).1 hx
    have hxNotCheck : blockParity x ∉ checkSpace := fun h => hxNot ⟨hxDual.1, h⟩
    have hThree := logical_weight_ge_three hxDual.2 hxNotCheck
    have hi (i : Fin 7) : (if blockParity x i ≠ 0 then d else 0) ≤ binaryWeight (block x i) := by
      split_ifs with h
      · apply hWeight.2
        refine ⟨block x i, hxDual.1 i, ?_, rfl⟩
        exact fun hm => h (((hC _).1 hm).2)
      · exact Nat.zero_le _
    calc
      3 * d ≤ binaryWeight (blockParity x) * d := Nat.mul_le_mul_right d hThree
      _ = ∑ i, if blockParity x i ≠ 0 then d else 0 := weight_mul_eq_sum _ _
      _ ≤ ∑ i, binaryWeight (block x i) := Finset.sum_le_sum fun i _ => hi i
      _ = binaryWeight x := (weight_blocks x).symm

/-- At depth zero the single wire has no checks; each successive step concatenates
seven copies of the inner code using the seven-qubit Steane check space. -/
def checks : (v : ℕ) → Submodule (ZMod 2) (Fin (7 ^ v) → ZMod 2)
  | 0 => ⊥
  | v + 1 => (pow_succ' 7 v).symm ▸ concatCheck (checks v)

private lemma parity_ones_pow (v : ℕ) : parity (ones : Fin (7 ^ v) → ZMod 2) = 1 := by
  simp [parity, ones, Nat.cast_pow, show (7 : ZMod 2) = 1 by decide]

private lemma checks_parity_zero : HasParityDescription (checks 0) := by
  intro x
  let bottom : Submodule (ZMod 2) (Fin 1 → ZMod 2) := ⊥
  change x ∈ bottom ↔ x ∈ binDual bottom ∧ parity x = 0
  have hx : x ∈ binDual bottom := by
    intro w hw
    have hw0 : w = 0 := (Submodule.mem_bot (ZMod 2)).1 hw
    simp [hw0]
  have hp : parity x = x 0 := Fin.sum_univ_one _
  rw [hp, and_iff_right hx]
  exact ⟨fun h => congrFun ((Submodule.mem_bot (ZMod 2)).1 h) 0,
    fun h => (Submodule.mem_bot (ZMod 2)).2 (funext fun i => by simpa [Fin.eq_zero i] using h)⟩

private lemma parity_cast {n n' : ℕ} (h : n = n') (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    HasParityDescription (h ▸ C) ↔ HasParityDescription C := by
  subst n'
  rfl

private lemma checks_parity (v : ℕ) : HasParityDescription (checks v) := by
  induction v with
  | zero => exact checks_parity_zero
  | succ v ih =>
    rw [checks, parity_cast]
    exact concatCheck_parity ih (parity_ones_pow v)

/-- The check space at every depth is the even-parity part of its binary dual. -/
lemma mem_checks_iff (v : ℕ) (x : Fin (7 ^ v) → ZMod 2) :
    x ∈ checks v ↔ x ∈ binDual (checks v) ∧ (∑ i, x i) = 0 :=
  checks_parity v x

/-- The same self-orthogonal check space can be used for both Pauli types. -/
lemma checks_le_binDual (v : ℕ) : checks v ≤ binDual (checks v) :=
  fun _ hx => ((mem_checks_iff v _).1 hx).1

/-- The all-ones word is a representative of the nontrivial logical coset. -/
lemma allOnes_is_logical (v : ℕ) :
    (fun _ : Fin (7 ^ v) => (1 : ZMod 2)) ∈ binDual (checks v) ∧
      (fun _ : Fin (7 ^ v) => (1 : ZMod 2)) ∉ checks v := by
  constructor
  · intro w hw
    rw [show w ⬝ᵥ (fun _ => (1 : ZMod 2)) = parity w from dot_ones_eq_parity w]
    exact ((mem_checks_iff v w).1 hw).2
  · intro h
    have he : parity (ones : Fin (7 ^ v) → ZMod 2) = 0 := ((mem_checks_iff v _).1 h).2
    rw [parity_ones_pow] at he
    exact one_ne_zero he

/-- The recursive syndrome test reduces to the inner tests and the base test on their parities. -/
lemma mem_binDual_checks_next_iff (v : ℕ) (x : Fin (7 * 7 ^ v) → ZMod 2) :
    x ∈ binDual (concatCheck (checks v)) ↔
      (∀ i : Fin 7, block x i ∈ binDual (checks v)) ∧ blockParity x ∈ binDual checkSpace :=
  mem_binDual_concatCheck_iff (checks_parity v) (parity_ones_pow v) x

private lemma checks_weight_zero : LogicalWeight (checks 0) 1 := by
  change LogicalWeight (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2)) 1
  constructor
  · refine ⟨ones, ?_, ?_, ?_⟩
    · intro w hw
      simp [(Submodule.mem_bot (ZMod 2)).1 hw]
    · intro h
      have h0 := congrFun ((Submodule.mem_bot (ZMod 2)).1 h) 0
      exact (one_ne_zero : (1 : ZMod 2) ≠ 0) h0
    · decide
  · rintro w ⟨x, _, hx, rfl⟩
    have hx₀ : x 0 ≠ 0 := by
      intro h
      apply hx
      exact (Submodule.mem_bot (ZMod 2)).2 (funext fun i => by simpa [Fin.eq_zero i] using h)
    simp [binaryWeight, Finset.card_filter, hx₀]

private lemma weight_cast {n n' : ℕ} (h : n = n')
    (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (d : ℕ) :
    LogicalWeight (h ▸ C) d ↔ LogicalWeight C d := by
  subst n'
  rfl

/-- The minimum weight of a nontrivial logical binary word is exactly `3 ^ v`. -/
lemma logical_binary_distance (v : ℕ) :
    IsLeast {w | ∃ x ∈ binDual (checks v), x ∉ checks v ∧ binaryWeight x = w} (3 ^ v) := by
  change LogicalWeight (checks v) (3 ^ v)
  induction v with
  | zero => exact checks_weight_zero
  | succ v ih =>
    rw [checks, weight_cast, pow_succ']
    exact concatCheck_weight (checks_parity v) (parity_ones_pow v) ih

end QSampVerif.Steane
