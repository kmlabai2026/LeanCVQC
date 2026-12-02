import Theorems.Lem_QSampVerif_DistillationTrapHadamard

set_option autoImplicit false

namespace QSampVerif.Distillation

open QAlgorithms Steane CSS
open scoped Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Half (v : ℕ) := 3 * 7 ^ v

private def boolToBinary : Bool →+* ZMod 2 where
  toFun b := if b then 1 else 0
  map_one' := rfl
  map_zero' := rfl
  map_mul' a b := by cases a <;> cases b <;> decide
  map_add' a b := by cases a <;> cases b <;> decide

private theorem dotBits_binary {n : ℕ} (x y : Word n) :
    boolToBinary (dotBits (bitsOfZMod x) (bitsOfZMod y)) = x ⬝ᵥ y := by
  unfold dotBits dotProduct
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hBinary : ∀ a b : ZMod 2,
      boolToBinary (decide (a = 1) && decide (b = 1)) = a * b := by decide
  exact hBinary _ _

/-- The binary Walsh matrix used by the CSS basis change is exactly the repository's
normalized (n)-fold Hadamard matrix. -/
theorem hadamardN_binary_entry {n : ℕ} (x y : Word n) :
    hadamardN n (bitsOfZMod y) (bitsOfZMod x) =
      plusTrapAmplitude n * PauliBinary.sign (y ⬝ᵥ x) := by
  rw [dotProduct_comm y x, ← dotBits_binary]
  cases h : dotBits (bitsOfZMod x) (bitsOfZMod y) <;>
    simp [hadamardN, h, boolToBinary, plusTrapAmplitude]

private theorem sum_character_subgroup {n : ℕ} (V : AddSubgroup (Word n)) (z : Word n) :
    (open Classical in ∑ x : Word n, if x ∈ V then PauliBinary.sign (z ⬝ᵥ x) else 0) =
      open Classical in if z ∈ cssPhaseStabilizers V then
        ((Finset.univ.filter fun x : Word n => x ∈ V).card : ℂ) else 0 := by
  classical
  let f : Word n → ℂ := fun x => if x ∈ V then PauliBinary.sign (z ⬝ᵥ x) else 0
  change (∑ x, f x) = _
  by_cases hz : z ∈ cssPhaseStabilizers V
  · rw [if_pos hz]
    change ∀ x ∈ V, z ⬝ᵥ x = 0 at hz
    have he (x : Word n) : f x = if x ∈ V then 1 else 0 := by
      by_cases hx : x ∈ V <;> simp [f, hx, hz]
    simp_rw [he]
    rw [← Finset.sum_filter]
    simp
  · rw [if_neg hz]
    change ¬∀ x ∈ V, z ⬝ᵥ x = 0 at hz
    push Not at hz
    obtain ⟨v, hv, hvz⟩ := hz
    have hNeg : PauliBinary.sign (z ⬝ᵥ v) = -1 := by simp [PauliBinary.sign, hvz]
    have hShift (x : Word n) : f (x + v) = -f x := by
      by_cases hx : x ∈ V
      · simp [f, hx, V.add_mem hx hv, dotProduct_add, PauliBinary.sign_add, hNeg]
      · have hxv : x + v ∉ V := fun h => hx ((V.add_mem_cancel_right hv).mp h)
        simp [f, hx, hxv]
    have hs : (∑ x : Word n, f (x + v)) = ∑ x : Word n, f x :=
      Fintype.sum_equiv (Equiv.addRight v) _ _ (fun _ => rfl)
    simp_rw [hShift, Finset.sum_neg_distrib] at hs
    linear_combination (-1 / 2 : ℂ) * hs

/-- Apply all physical Hadamards to amplitudes indexed by binary words. -/
noncomputable def binaryWalsh {n : ℕ} (ψ : Word n → ℂ) (y : Word n) : ℂ :=
  plusTrapAmplitude n * ∑ x, PauliBinary.sign (y ⬝ᵥ x) * ψ x

theorem binaryWalsh_apply {n : ℕ} (ψ : Word n → ℂ) (y : Word n) :
    (hadamardN n *ᵥ (ψ ∘ (PauliBinary.bitsEquiv n).symm)) (bitsOfZMod y) = binaryWalsh ψ y := by
  change (∑ b : Qubits n, hadamardN n (bitsOfZMod y) b * ψ ((PauliBinary.bitsEquiv n).symm b)) = _
  calc
    _ = ∑ x : Word n, hadamardN n (bitsOfZMod y) (bitsOfZMod x) * ψ x := by
      exact Fintype.sum_equiv (PauliBinary.bitsEquiv n).symm _ _ (fun b => by
        simp only [← PauliBinary.bitsEquiv_apply, Equiv.apply_symm_apply])
    _ = _ := by simp only [hadamardN_binary_entry, mul_assoc, binaryWalsh, Finset.mul_sum]

/-- Transform a uniform CSS support with a character and obtain the translated dual support. -/
theorem binaryWalsh_css_character {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ) (z y : Word n) :
    binaryWalsh (fun x => PauliBinary.sign (z ⬝ᵥ x) * cssAmplitudes V s x) y =
      open Classical in if y + z ∈ cssPhaseStabilizers V then
        plusTrapAmplitude n * (Finset.univ.filter fun x : Word n => x ∈ V).card * s else 0 := by
  classical
  unfold binaryWalsh
  have he (x : Word n) : PauliBinary.sign (y ⬝ᵥ x) *
      (PauliBinary.sign (z ⬝ᵥ x) * cssAmplitudes V s x) =
      (if x ∈ V then PauliBinary.sign ((y + z) ⬝ᵥ x) else 0) * s := by
    by_cases hx : x ∈ V <;> simp [cssAmplitudes, hx, add_dotProduct, PauliBinary.sign_add, mul_assoc]
  simp_rw [he]
  rw [← Finset.sum_mul, sum_character_subgroup]
  split <;> simp [mul_assoc]

private def trapBlockHom {n : ℕ} (j : Fin 3) : Word (3 * n) →+ Word n where
  toFun x := trapBlock x j
  map_zero' := rfl
  map_add' _ _ := rfl

private def hadamardHalfSupport (v : ℕ) : AddSubgroup (Word (Half v)) :=
  (binDual (checks v)).toAddSubgroup.comap (trapBlockHom 0) ⊓ (trapBlockHom 1).ker

private theorem mem_hadamardHalfSupport (v : ℕ) (x : Word (Half v)) :
    x ∈ hadamardHalfSupport v ↔ trapBlock x 0 ∈ binDual (checks v) ∧ trapBlock x 1 = 0 := Iff.rfl

private theorem dual_dual_checks (v : ℕ) (x : Word (7 ^ v)) :
    (∀ y ∈ binDual (checks v), x ⬝ᵥ y = 0) ↔ x ∈ checks v := by
  constructor
  · intro h
    apply (mem_checks_iff v x).mpr
    constructor
    · intro y hy
      rw [dotProduct_comm]
      exact h y (checks_le_binDual v hy)
    · simpa [dotProduct] using h (fun _ => 1) (allOnes_is_logical v).1
  · intro hx y hy
    exact hy x hx

private theorem hadamardHalfDual (v : ℕ) (x : Word (Half v)) :
    x ∈ cssPhaseStabilizers (hadamardHalfSupport v) ↔
      trapBlock x 0 ∈ checks v ∧ trapBlock x 2 = 0 := by
  change (∀ y ∈ hadamardHalfSupport v, x ⬝ᵥ y = 0) ↔ _
  constructor
  · intro h
    constructor
    · apply (dual_dual_checks v _).mp
      intro y hy
      let p := trapJoin (![y, 0, 0] : Fin 3 → Word (7 ^ v))
      have hp : p ∈ hadamardHalfSupport v := by simp [mem_hadamardHalfSupport, p, hy]
      have he := h p hp
      rw [trap_dotProduct] at he
      simpa [p] using he
    · funext j
      let p := trapJoin (![0, 0, Pi.single j 1] : Fin 3 → Word (7 ^ v))
      have hp : p ∈ hadamardHalfSupport v := by simp [mem_hadamardHalfSupport, p]
      have he := h p hp
      rw [trap_dotProduct] at he
      simpa [p, dotProduct_single] using he
  · rintro ⟨hxData, hxPlus⟩ y hy
    obtain ⟨hyData, hyZero⟩ := (mem_hadamardHalfSupport v y).mp hy
    rw [trap_dotProduct, hxPlus, hyZero, zero_dotProduct, dotProduct_zero, add_zero, add_zero]
    exact (dual_dual_checks v _).mpr hxData _ hyData

private theorem add_mask_mem_checks (v : ℕ) (x : Word (7 ^ v)) (t : ZMod 2) :
    x + (fun _ => t) ∈ checks v ↔ x ∈ binDual (checks v) ∧ (∑ j, x j) = t := by
  have hConst : (fun _ : Fin (7 ^ v) => t) ∈ binDual (checks v) := by
    obtain h | h := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) t
    · rw [h]
      exact (binDual (checks v)).zero_mem
    · rw [h]
      exact (allOnes_is_logical v).1
  have hParity : (∑ j : Fin (7 ^ v), t) = t := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    rw [show ((7 : ℕ) : ZMod 2) = 1 by decide, one_pow, one_mul]
  have hDual : x + (fun _ => t) ∈ binDual (checks v) ↔ x ∈ binDual (checks v) :=
    (binDual (checks v)).toAddSubgroup.add_mem_cancel_right hConst
  rw [mem_checks_iff, hDual]
  simp only [Pi.add_apply, Finset.sum_add_distrib, hParity]
  have h : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
  rw [h]

private def halfPhaseMask {n : ℕ} (c : ZMod 2) : Word (3 * n) :=
  trapJoin ![(fun _ => c), 0, 0]

private theorem halfPhaseMask_dot {n : ℕ} (c : ZMod 2) (x : Word (3 * n)) :
    halfPhaseMask c ⬝ᵥ x = c * ∑ j, trapBlock x 0 j := by
  simp only [trap_dotProduct, halfPhaseMask, trapBlock_trapJoin, Matrix.cons_val_zero]
  simp [dotProduct, Finset.mul_sum]

private theorem mem_halfRotatedPair_iff (v : ℕ) (x : Word (2 * Half v))
    (hLeft : pairBlock x 0 ∈ hadamardHalfSupport v) :
    pairBlock x 1 + halfPhaseMask (∑ j, trapBlock (pairBlock x 0) 0 j) ∈
        cssPhaseStabilizers (hadamardHalfSupport v) ↔ x ∈ trapPairSpace v true := by
  rw [hadamardHalfDual]
  have hL := (mem_hadamardHalfSupport v _).mp hLeft
  -- The added character acts only on the second data block.
  have hTrap : trapBlock (pairBlock x 1 + halfPhaseMask (∑ j, trapBlock (pairBlock x 0) 0 j)) 2 =
      trapBlock (pairBlock x 1) 2 := by
    change trapBlock (pairBlock x 1) 2 + trapBlock (halfPhaseMask (∑ j, trapBlock (pairBlock x 0) 0 j)) 2 = _
    simp [halfPhaseMask]
  have hData : trapBlock (pairBlock x 1 + halfPhaseMask (∑ j, trapBlock (pairBlock x 0) 0 j)) 0 =
      trapBlock (pairBlock x 1) 0 + (fun _ => ∑ j, trapBlock (pairBlock x 0) 0 j) := by
    change trapBlock (pairBlock x 1) 0 + trapBlock (halfPhaseMask (∑ j, trapBlock (pairBlock x 0) 0 j)) 0 = _
    simp [halfPhaseMask]
  rw [hTrap, hData, add_mask_mem_checks]
  change _ ↔ (trapBlock (pairBlock x 0) 0 ∈ binDual (checks v) ∧
      trapBlock (pairBlock x 1) 0 ∈ binDual (checks v) ∧
      (∑ j, trapBlock (pairBlock x 0) 0 j) = (∑ j, trapBlock (pairBlock x 1) 0 j)) ∧
      ((trapBlock (pairBlock x 0) 1, trapBlock (pairBlock x 1) 2) = (0, 0))
  simp only [Prod.mk.injEq, hL.1, hL.2, true_and]
  tauto

/-- Apply the tensor of physical Hadamards on the Hadamard pair's second half. -/
noncomputable def trapHadamardCommonFrame (v : ℕ) (x : Word (2 * Half v)) : ℂ :=
  binaryWalsh (fun y => trapHadamardAmplitudes v (pairJoin ![pairBlock x 0, y])) (pairBlock x 1)

private noncomputable def hadamardRawScale (v : ℕ) : ℂ :=
  (1 / 2 : ℂ) * (logicalNormalization v * plusTrapAmplitude (7 ^ v)) ^ 2

/-- The common amplitude in the rotated support, expressed using the exact Walsh scale. -/
noncomputable def trapHadamardCommonScale (v : ℕ) : ℂ :=
  open Classical in
  plusTrapAmplitude (Half v) * (Finset.univ.filter fun y : Word (Half v) => y ∈ hadamardHalfSupport v).card *
    hadamardRawScale v

theorem trapHadamardCommonScale_ne (v : ℕ) (hScale : logicalNormalization v * plusTrapAmplitude (7 ^ v) ≠ 0) :
    trapHadamardCommonScale v ≠ 0 := by
  classical
  have hCard : 0 < (Finset.univ.filter fun y : Word (Half v) => y ∈ hadamardHalfSupport v).card :=
    Finset.card_pos.mpr ⟨0, by simp⟩
  have hBase : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  unfold trapHadamardCommonScale plusTrapAmplitude hadamardRawScale
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hBase) (by exact_mod_cast hCard.ne'))
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hScale))

/-- The physical Hadamard basis change gives a CSS uniform state in exactly the support
whose complementary decoded checks were verified for the rotated trap pair. -/
theorem trapHadamardCommonFrame_css (v : ℕ) :
    trapHadamardCommonFrame v =
      cssAmplitudes (trapPairSpace v true) (trapHadamardCommonScale v) := by
  classical
  funext x
  let l := pairBlock x 0
  let r := pairBlock x 1
  let z : Word (Half v) := halfPhaseMask (∑ j, trapBlock l 0 j)
  have hTerm (y : Word (Half v)) :
      trapHadamardAmplitudes v (pairJoin ![l, y]) =
        if l ∈ hadamardHalfSupport v then
          PauliBinary.sign (z ⬝ᵥ y) * cssAmplitudes (hadamardHalfSupport v) (hadamardRawScale v) y else 0 := by
    unfold trapHadamardAmplitudes
    simp only [pairBlock_pairJoin, Matrix.cons_val_zero]
    change (if l ∈ hadamardHalfSupport v ∧ y ∈ hadamardHalfSupport v then
      hadamardRawScale v * PauliBinary.sign ((∑ j, trapBlock l 0 j) * ∑ j, trapBlock y 0 j) else 0) = _
    dsimp only [z]
    rw [halfPhaseMask_dot]
    by_cases hL : l ∈ hadamardHalfSupport v <;> by_cases hY : y ∈ hadamardHalfSupport v <;>
      simp [hL, hY, cssAmplitudes, mul_comm]
  unfold trapHadamardCommonFrame cssAmplitudes
  change binaryWalsh (fun y => trapHadamardAmplitudes v (pairJoin ![l, y])) r = _
  simp_rw [hTerm]
  by_cases hL : l ∈ hadamardHalfSupport v
  · simp only [if_pos hL]
    rw [binaryWalsh_css_character]
    exact if_congr (mem_halfRotatedPair_iff v x hL) rfl rfl
  · have hNo : x ∉ trapPairSpace v true := by
      intro h
      change (trapBlock (pairBlock x 0) 0 ∈ binDual (checks v) ∧
        trapBlock (pairBlock x 1) 0 ∈ binDual (checks v) ∧ _) ∧
        ((trapBlock (pairBlock x 0) 1, trapBlock (pairBlock x 1) 2) = (0, 0)) at h
      exact hL ⟨h.1.1, congrArg Prod.fst h.2⟩
    simp [hL, hNo, binaryWalsh]

private theorem word_add_self {n : ℕ} (x : Word n) : x + x = 0 := by
  funext j
  exact (by decide : ∀ a : ZMod 2, a + a = 0) (x j)

/-- In the rotated half, the bit and phase labels are interchanged. The displayed order of
the operations is Z after X on the transformed amplitude formula. -/
theorem binaryWalsh_xz {n : ℕ} (ψ : Word n → ℂ) (a z y : Word n) :
    binaryWalsh (fun x => PauliBinary.sign (z ⬝ᵥ (x + a)) * ψ (x + a)) y =
      PauliBinary.sign (y ⬝ᵥ a) * binaryWalsh ψ (y + z) := by
  unfold binaryWalsh
  have hSum :
      (∑ x : Word n, PauliBinary.sign (y ⬝ᵥ x) * (PauliBinary.sign (z ⬝ᵥ (x + a)) * ψ (x + a))) =
        ∑ x : Word n, PauliBinary.sign (y ⬝ᵥ a) * (PauliBinary.sign ((y + z) ⬝ᵥ x) * ψ x) := by
    apply Fintype.sum_equiv (Equiv.addRight a)
    intro x
    change _ = PauliBinary.sign (y ⬝ᵥ a) *
      (PauliBinary.sign ((y + z) ⬝ᵥ (x + a)) * ψ (x + a))
    have hXA : a + (x + a) = x := by
      calc
        _ = x + (a + a) := by abel
        _ = _ := by rw [word_add_self, add_zero]
    have hPhase : y ⬝ᵥ x + z ⬝ᵥ (x + a) = y ⬝ᵥ a + (y + z) ⬝ᵥ (x + a) := by
      rw [add_dotProduct, ← add_assoc, ← dotProduct_add, hXA]
    simp only [← mul_assoc, ← PauliBinary.sign_add, hPhase]
  rw [hSum, ← Finset.mul_sum]
  ring

private def reverseControlBasisEquiv (n : ℕ) : (Fin 4 → Word n) ≃ (Fin 4 → Word n) where
  toFun := transversalBackwardReverse
  invFun := propagateZLabels
  left_inv x := by
    funext j k
    fin_cases j <;> simp [transversalBackwardReverse, propagateZLabels] <;> ring_nf
    all_goals simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero, zero_add]
  right_inv x := by
    funext j k
    fin_cases j <;> simp [transversalBackwardReverse, propagateZLabels] <;> ring_nf
    all_goals simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero, zero_add]

private theorem transversal_bilinear_pairing {n : ℕ} (x y : Fin 4 → Word n) :
    (∑ j : Fin 4, transversalBackward x j ⬝ᵥ transversalBackwardReverse y j) =
      ∑ j : Fin 4, x j ⬝ᵥ y j := by
  simp [Fin.sum_univ_four, transversalBackward, transversalBackwardReverse, add_dotProduct, dotProduct_add]
  ring_nf
  simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero]

/-- Apply Hadamard to all four copies of one logical half. -/
noncomputable def fourWalsh {n : ℕ} (ψ : (Fin 4 → Word n) → ℂ) (x : Fin 4 → Word n) : ℂ :=
  (plusTrapAmplitude n) ^ 4 * ∑ y, PauliBinary.sign (∑ j : Fin 4, x j ⬝ᵥ y j) * ψ y

/-- Rotating the four second halves by Hadamard turns the reverse-control distillation
circuit into the ordinary one, even with entangled data in the input. -/
theorem fourWalsh_reverseControl_covariance {n : ℕ} (ψ : (Fin 4 → Word n) → ℂ) (x : Fin 4 → Word n) :
    fourWalsh (ψ ∘ transversalBackwardReverse) x = fourWalsh ψ (transversalBackward x) := by
  unfold fourWalsh
  congr 1
  apply Fintype.sum_equiv (reverseControlBasisEquiv n)
  intro y
  change PauliBinary.sign (∑ j : Fin 4, x j ⬝ᵥ y j) * ψ (transversalBackwardReverse y) =
    PauliBinary.sign (∑ j : Fin 4, transversalBackward x j ⬝ᵥ transversalBackwardReverse y j) *
      ψ (transversalBackwardReverse y)
  rw [transversal_bilinear_pairing]

private theorem binaryWalsh_zero {n : ℕ} (y : Word n) :
    binaryWalsh (0 : Word n → ℂ) y = 0 := by
  simp [binaryWalsh]

private theorem binaryWalsh_cssWithPauli_unsupported {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ)
    (a z y : Word n) (hy : y + z ∉ cssPhaseStabilizers V) :
    binaryWalsh (cssWithPauli V s a z) y = 0 := by
  classical
  unfold cssWithPauli
  rw [binaryWalsh_xz]
  have he := binaryWalsh_css_character V s 0 (y + z)
  simp only [zero_dotProduct, PauliBinary.sign_zero, one_mul, add_zero, if_neg hy] at he
  rw [he, mul_zero]

/-- For every Pauli component, the CSS X projector is exactly the physical Hadamard
measurement check in the rotated outcome coordinates. -/
theorem binaryWalsh_cssCheckX_withPauli {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ)
    (a z y : Word n) :
    binaryWalsh (cssCheckX V (cssWithPauli V s a z)) y =
      open Classical in
      if y ∈ cssPhaseStabilizers V then binaryWalsh (cssWithPauli V s a z) y else 0 := by
  classical
  rw [cssCheckX_withPauli]
  by_cases hz : z ∈ cssPhaseStabilizers V <;> by_cases hy : y ∈ cssPhaseStabilizers V
  · rw [if_pos hz, if_pos hy]
  · have h : y + z ∉ cssPhaseStabilizers V := fun h => hy (((cssPhaseStabilizers V).add_mem_cancel_right hz).mp h)
    rw [if_pos hz, if_neg hy, binaryWalsh_cssWithPauli_unsupported V s a z y h]
  · have h : y + z ∉ cssPhaseStabilizers V := fun h => hz (((cssPhaseStabilizers V).add_mem_cancel_left hy).mp h)
    rw [if_neg hz, if_pos hy, binaryWalsh_zero, binaryWalsh_cssWithPauli_unsupported V s a z y h]
  · rw [if_neg hz, if_neg hy, binaryWalsh_zero]

theorem sum_character_all_words {n : ℕ} (z : Word n) :
    (∑ x : Word n, PauliBinary.sign (z ⬝ᵥ x)) =
      if z = 0 then (Fintype.card (Word n) : ℂ) else 0 := by
  classical
  have hOrth : z ∈ cssPhaseStabilizers (⊤ : AddSubgroup (Word n)) ↔ z = 0 := by
    change (∀ x ∈ (⊤ : AddSubgroup (Word n)), z ⬝ᵥ x = 0) ↔ z = 0
    constructor
    · intro h
      funext j
      simpa only [dotProduct_single, mul_one, Pi.zero_apply] using h (Pi.single j 1) (by simp)
    · rintro rfl x hx
      simp
  have he := sum_character_subgroup (⊤ : AddSubgroup (Word n)) z
  simpa [hOrth] using he

private theorem sum_cssWithPauli_Z {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ)
    (a y : Word n) :
    (∑ z : Word n, cssWithPauli V s a z y) =
      if y = a then (Fintype.card (Word n) : ℂ) * s else 0 := by
  classical
  simp only [cssWithPauli]
  rw [← Finset.sum_mul]
  have hSum : (∑ z : Word n, PauliBinary.sign (z ⬝ᵥ (y + a))) =
      if y + a = 0 then (Fintype.card (Word n) : ℂ) else 0 := by
    simp_rw [dotProduct_comm _ (y + a), sum_character_all_words]
  rw [hSum]
  by_cases h : y = a
  · subst y
    rw [word_add_self]
    simp [cssAmplitudes]
  · have h0 : y + a ≠ 0 := by
      intro hAdd
      apply h
      have he := congrArg (fun w : Word n => w + a) hAdd
      rw [add_assoc, word_add_self, add_zero, zero_add] at he
      exact he
    simp [h, h0]

/-- For a nonzero uniform amplitude, every arbitrary vector on one faulty copy is a
finite coherent sum of Pauli translates of the ideal input. -/
theorem cssWithPauli_span_all {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0)
    (ψ : Word n → ℂ) :
    ∃ c : Word n → ℂ, ∀ y, ψ y =
      ∑ a : Word n, ∑ z : Word n, c a * cssWithPauli V s a z y := by
  classical
  let size : ℂ := Fintype.card (Word n)
  have hSize : size ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨fun a => ψ a / (size * s), fun y => ?_⟩
  simp_rw [← Finset.mul_sum, sum_cssWithPauli_Z V s]
  rw [Finset.sum_eq_single y]
  · simp only [if_true]
    exact (div_mul_cancel₀ _ (mul_ne_zero hSize hs)).symm
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

end QSampVerif.Distillation
