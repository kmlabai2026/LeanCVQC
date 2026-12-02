import Theorems.Lem_QSampVerif_DistillationTransversal
import Definitions.QSampVerif_CSSCodespace

set_option autoImplicit false

namespace QSampVerif.Distillation

open QAlgorithms Steane CSS

private abbrev Word (n : ℕ) := Fin n → ZMod 2

/-- The three plaintext blocks, ordered as data, zero traps, and plus traps. -/
def trapBlock {n : ℕ} (x : Word (3 * n)) (part : Fin 3) : Word n :=
  fun j => x (finProdFinEquiv (part, j))

def trapJoin {n : ℕ} (x : Fin 3 → Word n) : Word (3 * n) :=
  fun j => x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

@[simp] theorem trapBlock_trapJoin {n : ℕ} (x : Fin 3 → Word n) (part : Fin 3) :
    trapBlock (trapJoin x) part = x part := by
  funext j
  simp [trapBlock, trapJoin]

theorem trap_dotProduct {n : ℕ} (x y : Word (3 * n)) :
    x ⬝ᵥ y = trapBlock x 0 ⬝ᵥ trapBlock y 0 + trapBlock x 1 ⬝ᵥ trapBlock y 1 +
      trapBlock x 2 ⬝ᵥ trapBlock y 2 := by
  unfold dotProduct
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 3 × Fin n ≃ _) (fun j => x j * y j),
    Fintype.sum_prod_type, Fin.sum_univ_three]
  rfl

/-- Support of the plaintext trap encoding of the logical zero ancilla. -/
def trapZeroSpace (v : ℕ) : AddSubgroup (Word (3 * 7 ^ v)) where
  carrier := {x | trapBlock x 0 ∈ checks v ∧ trapBlock x 1 = 0}
  zero_mem' := ⟨(checks v).zero_mem, rfl⟩
  add_mem' := by
    intro x y hx hy
    change trapBlock x 0 ∈ checks v ∧ trapBlock x 1 = 0 at hx
    change trapBlock y 0 ∈ checks v ∧ trapBlock y 1 = 0 at hy
    change trapBlock x 0 + trapBlock y 0 ∈ checks v ∧ trapBlock x 1 + trapBlock y 1 = 0
    exact ⟨(checks v).add_mem hx.1 hy.1, by rw [hx.2, hy.2, zero_add]⟩
  neg_mem' := by
    intro x hx
    change trapBlock x 0 ∈ checks v ∧ trapBlock x 1 = 0 at hx
    change -trapBlock x 0 ∈ checks v ∧ -trapBlock x 1 = 0
    exact ⟨(checks v).neg_mem hx.1, by rw [hx.2, neg_zero]⟩

/-- Amplitude of the plus trap tensor product on its computational basis. -/
noncomputable def plusTrapAmplitude (n : ℕ) : ℂ := ((Real.sqrt 2)⁻¹ : ℝ) ^ n

/-- The plaintext zero ancilla, as the tensor product of the existing encoded logical zero,
the computational zero traps, and the Hadamard plus traps. -/
noncomputable def trapZeroAmplitudes (v : ℕ) (x : Word (3 * 7 ^ v)) : ℂ :=
  (logicalState v false).ofLp (bitsOfZMod (trapBlock x 0)) *
    (if trapBlock x 1 = 0 then 1 else 0) * plusTrapAmplitude (7 ^ v)

private theorem parity_false_iff {n : ℕ} (x : Word n) :
    logicalParity x = false ↔ (∑ j, x j) = 0 := by
  change decide ((∑ j, x j) = 1) = false ↔ (∑ j, x j) = 0
  obtain h | h := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (∑ j, x j)
  all_goals simp [h]

private theorem logicalZero_amplitude (v : ℕ) (x : Word (7 ^ v)) :
    (logicalState v false).ofLp (bitsOfZMod x) =
      open Classical in if x ∈ checks v then logicalNormalization v else 0 := by
  classical
  rw [logicalState_amplitude]
  have h : (x ∈ binDual (checks v) ∧ logicalParity x = false) ↔ x ∈ checks v := by
    rw [parity_false_iff, Steane.mem_checks_iff]
  exact if_congr h rfl rfl

theorem trapZeroAmplitudes_css (v : ℕ) :
    trapZeroAmplitudes v =
      cssAmplitudes (trapZeroSpace v) (logicalNormalization v * plusTrapAmplitude (7 ^ v)) := by
  classical
  funext x
  unfold trapZeroAmplitudes cssAmplitudes
  rw [logicalZero_amplitude]
  have hSpace : x ∈ trapZeroSpace v ↔ trapBlock x 0 ∈ checks v ∧ trapBlock x 1 = 0 := Iff.rfl
  rw [if_congr hSpace rfl rfl]
  by_cases h₀ : trapBlock x 0 ∈ checks v <;> by_cases h₁ : trapBlock x 1 = 0 <;> simp [h₀, h₁]

theorem strictDec_steane (v : ℕ) (x : Word (7 ^ v)) :
    strictDecZ (checks v) x =
      open Classical in if x ∈ binDual (checks v) then some (logicalParity x) else none := by
  classical
  unfold strictDecZ
  by_cases h : x ∈ binDual (checks v)
  · have h' : ∀ w ∈ checks v, w ⬝ᵥ x = 0 := h
    rw [if_pos h, if_pos h']
    change some (decide ((fun _ => (1 : ZMod 2)) ⬝ᵥ x = 1)) = some (decide ((∑ j, x j) = 1))
    simp [dotProduct]
  · have h' : ¬ ∀ w ∈ checks v, w ⬝ᵥ x = 0 := h
    rw [if_neg h, if_neg h']

/-- The unpermuted, unpadded Section 7 check for a zero-state block measured in Z. -/
def trapZeroAcceptZ (v : ℕ) (x : Word (3 * 7 ^ v)) : Prop :=
  trapBlock x 1 = 0 ∧ strictDecZ (checks v) (trapBlock x 0) = some false

/-- The complementary X check has no logical outcome restriction. -/
def trapZeroAcceptX (v : ℕ) (x : Word (3 * 7 ^ v)) : Prop :=
  trapBlock x 2 = 0 ∧ ∃ b, strictDecX (checks v) (trapBlock x 0) = some b

theorem trapZeroAcceptZ_iff (v : ℕ) (x : Word (3 * 7 ^ v)) :
    trapZeroAcceptZ v x ↔ x ∈ trapZeroSpace v := by
  classical
  unfold trapZeroAcceptZ
  change _ ↔ trapBlock x 0 ∈ checks v ∧ trapBlock x 1 = 0
  rw [strictDec_steane, Steane.mem_checks_iff v (trapBlock x 0), ← parity_false_iff]
  by_cases h : trapBlock x 0 ∈ binDual (checks v) <;> simp [h, and_comm]

private theorem trapZeroAcceptX_decoded (v : ℕ) (x : Word (3 * 7 ^ v)) :
    trapZeroAcceptX v x ↔ trapBlock x 2 = 0 ∧ trapBlock x 0 ∈ binDual (checks v) := by
  classical
  unfold trapZeroAcceptX
  change (_ ∧ ∃ b, strictDecZ (checks v) (trapBlock x 0) = some b) ↔ _
  rw [strictDec_steane]
  by_cases h : trapBlock x 0 ∈ binDual (checks v) <;> simp [h]

theorem trapZeroAcceptX_iff (v : ℕ) (x : Word (3 * 7 ^ v)) :
    trapZeroAcceptX v x ↔ x ∈ cssPhaseStabilizers (trapZeroSpace v) := by
  rw [trapZeroAcceptX_decoded]
  change (_ ∧ _) ↔ ∀ y ∈ trapZeroSpace v, x ⬝ᵥ y = 0
  constructor
  · rintro ⟨hx₂, hx₀⟩ y hy
    change trapBlock y 0 ∈ checks v ∧ trapBlock y 1 = 0 at hy
    rw [trap_dotProduct, hx₂, hy.2, dotProduct_zero, zero_dotProduct, add_zero, add_zero, dotProduct_comm]
    exact hx₀ _ hy.1
  · intro h
    constructor
    · funext j
      let e : Word (7 ^ v) := Pi.single j 1
      let y := trapJoin (![0, 0, e] : Fin 3 → Word (7 ^ v))
      have hy : y ∈ trapZeroSpace v := by
        change trapBlock y 0 ∈ checks v ∧ trapBlock y 1 = 0
        simp [y]
      have he := h y hy
      rw [trap_dotProduct] at he
      simpa [y, e, dotProduct_single] using he
    · intro u hu
      let y := trapJoin (![u, 0, 0] : Fin 3 → Word (7 ^ v))
      have hy : y ∈ trapZeroSpace v := by
        change trapBlock y 0 ∈ checks v ∧ trapBlock y 1 = 0
        simp [y, hu]
      have he := h y hy
      rw [trap_dotProduct] at he
      simpa [y, dotProduct_comm] using he

/-- Pull a permuted physical basis label back to the three ordered plaintext blocks. -/
def trapUnpermute {n : ℕ} (π : Equiv.Perm (Fin n)) : Word n ≃+ Word n where
  toFun x := x ∘ π
  invFun x := x ∘ π.symm
  left_inv x := by funext j; simp [Function.comp_def]
  right_inv x := by funext j; simp [Function.comp_def]
  map_add' _ _ := rfl

theorem dotProduct_trapUnpermute {n : ℕ} (π : Equiv.Perm (Fin n)) (x y : Word n) :
    trapUnpermute π x ⬝ᵥ trapUnpermute π y = x ⬝ᵥ y := by
  exact Equiv.sum_comp π (fun j => x j * y j)

theorem phaseStabilizers_unpermute {n : ℕ} (V : AddSubgroup (Word n))
    (π : Equiv.Perm (Fin n)) (x : Word n) :
    x ∈ cssPhaseStabilizers (V.comap (trapUnpermute π).toAddMonoidHom) ↔
      trapUnpermute π x ∈ cssPhaseStabilizers V := by
  change (∀ y, trapUnpermute π y ∈ V → x ⬝ᵥ y = 0) ↔
    ∀ y ∈ V, trapUnpermute π x ⬝ᵥ y = 0
  constructor
  · intro h y hy
    obtain ⟨u, rfl⟩ := (trapUnpermute π).surjective y
    rw [dotProduct_trapUnpermute]
    exact h u hy
  · intro h y hy
    rw [← dotProduct_trapUnpermute π]
    exact h _ hy

/-- The ideal support after applying the common trap permutation. -/
def trapZeroPlaintextSpace (v : ℕ) (π : Equiv.Perm (Fin (3 * 7 ^ v))) : AddSubgroup (Word (3 * 7 ^ v)) :=
  (trapZeroSpace v).comap (trapUnpermute π).toAddMonoidHom

/-- The logical zero with both trap sets, permuted before application of the Pauli pad. -/
noncomputable def trapZeroPlaintextAmplitudes (v : ℕ) (π : Equiv.Perm (Fin (3 * 7 ^ v))) :
    Word (3 * 7 ^ v) → ℂ :=
  trapZeroAmplitudes v ∘ trapUnpermute π

theorem trapZeroPlaintextAmplitudes_css (v : ℕ) (π : Equiv.Perm (Fin (3 * 7 ^ v))) :
    trapZeroPlaintextAmplitudes v π =
      cssAmplitudes (trapZeroPlaintextSpace v π) (logicalNormalization v * plusTrapAmplitude (7 ^ v)) := by
  classical
  funext x
  unfold trapZeroPlaintextAmplitudes
  rw [Function.comp_apply, trapZeroAmplitudes_css]
  unfold cssAmplitudes
  exact if_congr Iff.rfl rfl rfl

theorem trapZeroPlaintextAcceptZ_iff (v : ℕ) (π : Equiv.Perm (Fin (3 * 7 ^ v))) (x : Word (3 * 7 ^ v)) :
    trapZeroAcceptZ v (trapUnpermute π x) ↔ x ∈ trapZeroPlaintextSpace v π :=
  trapZeroAcceptZ_iff v (trapUnpermute π x)

theorem trapZeroPlaintextAcceptX_iff (v : ℕ) (π : Equiv.Perm (Fin (3 * 7 ^ v))) (x : Word (3 * 7 ^ v)) :
    trapZeroAcceptX v (trapUnpermute π x) ↔ x ∈ cssPhaseStabilizers (trapZeroPlaintextSpace v π) :=
  (trapZeroAcceptX_iff v (trapUnpermute π x)).trans (phaseStabilizers_unpermute (trapZeroSpace v) π x).symm

/-- The aligned physical CNOTs preserve four honest plaintext trap-encoded zeros. -/
theorem trapZeroPlaintext_ideal_transversal (v : ℕ) (π : Equiv.Perm (Fin (3 * 7 ^ v)))
    (x : Fin 4 → Word (3 * 7 ^ v)) :
    (∏ j : Fin 4, trapZeroPlaintextAmplitudes v π (transversalBackward x j)) =
      ∏ j : Fin 4, trapZeroPlaintextAmplitudes v π (x j) := by
  simp only [trapZeroPlaintextAmplitudes_css]
  exact fourCSS_ideal_transversalBackward _ _ x

end QSampVerif.Distillation
