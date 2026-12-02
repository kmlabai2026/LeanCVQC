import Solutions.Sol_QSampVerif_lemma_4_3
import Theorems.Lem_QSampVerif_Teleportation

set_option autoImplicit false

namespace QSampVerif.TrapCopy

open QAlgorithms
open scoped Matrix Kronecker

/-- Trap and dummy plaintexts in the brickwork trap copy. -/
noncomputable def vertexKet (isTrap : Bool) : Bool → ℂ :=
  if isTrap then equatorialState 0 else fun b => if b then 0 else 1

def pairKet (u v : Bool → ℂ) : Bool × Bool → ℂ := fun p => u p.1 * v p.2

noncomputable def edgeKet (leftTrap : Bool) : Bool × Bool → ℂ :=
  pairKet (vertexKet leftTrap) (vertexKet (!leftTrap))

private theorem pair_mulVec (A B : Matrix Bool Bool ℂ) (u v : Bool → ℂ) :
    (A ⊗ₖ B) *ᵥ pairKet u v = pairKet (A *ᵥ u) (B *ᵥ v) := by
  funext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, pairKet, Matrix.kronecker_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Each graph edge links a trap and a dummy, so the plaintext gate acts trivially. -/
theorem controlledZ_edgeKet (d : Bool) :
    controlled pauliZ *ᵥ edgeKet d = edgeKet d := by
  funext ⟨a, b⟩
  cases d <;> cases a <;> cases b <;>
    simp [edgeKet, pairKet, vertexKet, controlled, pauliZ, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

private theorem controlledZ_involutive :
    controlled pauliZ * controlled pauliZ = (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [controlled, pauliZ, Matrix.mul_apply, Fintype.sum_prod_type]

/-- After the literal encrypted CZ, the updated pads encrypt the same trap plaintext.
The phase is independent of the basis components of the input. -/
theorem encryptedCZ_edgeKet (d : Bool) (x y : ZMod 2) (t u : ZMod 8) :
    let k := updateCZ x t y u
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      controlled pauliZ *ᵥ ((padXT x t ⊗ₖ padXT y u) *ᵥ edgeKet d) =
        ω • ((padXT k.1 k.2.1 ⊗ₖ padXT k.2.2.1 k.2.2.2) *ᵥ edgeKet d) := by
  let k := updateCZ x t y u
  obtain ⟨ω, hNorm, hKey⟩ := VerifiedMilestones.lemma_4_3 x y t u
  have h := congrArg (fun M => controlled pauliZ * M * controlled pauliZ) hKey
  have hEnc :
      controlled pauliZ * (padXT x t ⊗ₖ padXT y u) =
        ω • ((padXT k.1 k.2.1 ⊗ₖ padXT k.2.2.1 k.2.2.2) * controlled pauliZ) := by
    simp only [Matrix.mul_assoc, controlledZ_involutive, Matrix.mul_one, Matrix.mul_smul] at h
    simpa only [← Matrix.mul_assoc (controlled pauliZ) (controlled pauliZ), controlledZ_involutive,
      Matrix.one_mul, Matrix.smul_mul] using h
  refine ⟨ω, hNorm, ?_⟩
  rw [Matrix.mulVec_mulVec, hEnc, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, controlledZ_edgeKet]

/-- The horizontal trap-copy step with the paper's masked phase, before the raw report. -/
noncomputable def horizontalCiphertext (d : Bool) (x y r : ZMod 2) (t u : ZMod 8) : Bool × Bool → ℂ :=
  let k := updateCZ x t y u
  ((hadamard * gateT ^ (teleportInstruction 0 k.1 k.2.1 r).val) ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ
    (controlled pauliZ *ᵥ ((padXT x t ⊗ₖ padXT y u) *ᵥ edgeKet d))

private theorem masked_outcome_phase_eq (x r : ZMod 2) (t : ZMod 8) :
    teleportInstruction 0 x t r = (if x = 0 then -t else t) + 4 * (r.val : ZMod 8) := by
  revert x r t
  decide

/-- The raw outcome has exactly the masked plaintext branch. The surviving endpoint
keeps its CZ-updated pad and its original trap or dummy plaintext. -/
theorem horizontalCiphertext_branch (d : Bool) (x y r : ZMod 2) (t u : ZMod 8) :
    let k := updateCZ x t y u
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ b q,
      horizontalCiphertext d x y r t u (b, q) =
        ω * ((pauliX ^ r.val * pauliZ ^ k.1.val * hadamard) *ᵥ vertexKet d) b *
          (padXT k.2.2.1 k.2.2.2 *ᵥ vertexKet (!d)) q := by
  let k := updateCZ x t y u
  obtain ⟨a, ha, hCZ⟩ := encryptedCZ_edgeKet d x y t u
  obtain ⟨e, he, hH⟩ := teleportInstruction_pad 0 k.2.1 k.1 r
  have hOp :
      (hadamard * gateT ^ (teleportInstruction 0 k.1 k.2.1 r).val) * padXT k.1 k.2.1 =
        e • (pauliX ^ r.val * pauliZ ^ k.1.val * hadamard) := by
    simpa only [ZMod.val_zero, pow_zero, Matrix.mul_one, Matrix.mul_assoc] using hH
  refine ⟨a * e, by simp [ha, he], fun b q => ?_⟩
  change (((hadamard * gateT ^ (teleportInstruction 0 k.1 k.2.1 r).val) ⊗ₖ
    (1 : Matrix Bool Bool ℂ)) *ᵥ (controlled pauliZ *ᵥ ((padXT x t ⊗ₖ padXT y u) *ᵥ edgeKet d))) (b, q) = _
  rw [hCZ, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    hOp]
  change (_ • ((_ ⊗ₖ _) *ᵥ pairKet (vertexKet d) (vertexKet (!d)))) (b, q) = _
  rw [pair_mulVec]
  simp only [pairKet, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  ring

private theorem h_trap : hadamard *ᵥ vertexKet true = vertexKet false := by
  funext b
  have hR : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hC : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by exact_mod_cast hR
  let s := (Real.sqrt 2 : ℂ)⁻¹
  have hs : s * s + s * s = 1 := by
    change (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
      (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1
    rw [← pow_two, ← two_mul, inv_pow, hC]
    norm_num
  cases b with
  | false =>
    have hTwo : 2 * (s * s) = 1 := by rw [two_mul, hs]
    simpa [hadamard, vertexKet, equatorialState, Matrix.mulVec, dotProduct, s] using hTwo
  | true => simp [hadamard, vertexKet, equatorialState, Matrix.mulVec, dotProduct]

private theorem trap_one_raw_outcome (r x : ZMod 2) (b : Bool) :
    ((pauliX ^ r.val * pauliZ ^ x.val * hadamard) *ᵥ vertexKet true) b =
      if b = decide (r = 1) then (1 : ℂ) else 0 := by
  have hBits : ∀ q : ZMod 2, q = 0 ∨ q = 1 := by decide
  rw [← Matrix.mulVec_mulVec, h_trap]
  rcases hBits r with rfl | rfl <;> rcases hBits x with rfl | rfl <;> cases b <;>
    simp [ZMod.val_one, pauliX, pauliZ, vertexKet, Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- An honest measured trap has report `r` exactly. The verifier's recovered bit is zero,
while the retained ciphertext is unchanged except for its updated pad and a phase. -/
theorem horizontalCiphertext_trap_wrong_zero (x y r : ZMod 2) (t u : ZMod 8) (b q : Bool)
    (h : b ≠ decide (r = 1)) : horizontalCiphertext true x y r t u (b, q) = 0 := by
  obtain ⟨ω, _, hRaw⟩ := horizontalCiphertext_branch true x y r t u
  rw [hRaw, trap_one_raw_outcome, if_neg h, mul_zero, zero_mul]

theorem horizontalCiphertext_trap_live_norm (x y r : ZMod 2) (t u : ZMod 8) (q : Bool) :
    let k := updateCZ x t y u
    ‖horizontalCiphertext true x y r t u (decide (r = 1), q)‖ =
      ‖(padXT k.2.2.1 k.2.2.2 *ᵥ vertexKet false) q‖ := by
  obtain ⟨ω, hNorm, hRaw⟩ := horizontalCiphertext_branch true x y r t u
  rw [hRaw, trap_one_raw_outcome, if_pos rfl, mul_one, norm_mul, hNorm, one_mul]
  rfl

/-- The public checkerboard color on the row and column coordinates. -/
def brickColor {m L : ℕ} (x : Fin m × Fin L) : Bool := decide ((x.1.val + x.2.val) % 2 = 1)

/-- Both nearest-neighbor directions in the brickwork graph cross the color classes. -/
theorem brickColor_neighbor {m L : ℕ} (x y : Fin m × Fin L)
    (h : (x.1 = y.1 ∧ x.2.val + 1 = y.2.val) ∨ (x.2 = y.2 ∧ x.1.val + 1 = y.1.val)) :
    brickColor x ≠ brickColor y := by
  have hParity : x.1.val + x.2.val + 1 = y.1.val + y.2.val := by
    rcases h with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩
    · simp only [h₁]; omega
    · simp only [h₂]; omega
  unfold brickColor
  by_cases hx : (x.1.val + x.2.val) % 2 = 1
  · have hy : (y.1.val + y.2.val) % 2 ≠ 1 := by omega
    simp [hx, hy]
  · have hy : (y.1.val + y.2.val) % 2 = 1 := by omega
    simp [hx, hy]

/-- A fixed flip anywhere on the measured trap color rejects that color. This is the
per-copy accept predicate after the Pauli history has been isolated. -/
def acceptsTrapColor {V : Type*} [DecidableEq V] (measured : Finset V)
    (color flip : V → Bool) (d : Bool) : Prop :=
  ∀ v ∈ measured, color v = d → flip v = false

open Classical in
theorem trapColor_average_le_half {V : Type*} [DecidableEq V] (measured : Finset V)
    (color flip : V → Bool) (hFlip : ∃ v ∈ measured, flip v = true) :
    (1 / 2 : ℝ) * (∑ d : Bool, if acceptsTrapColor measured color flip d then (1 : ℝ) else 0) ≤ 1 / 2 := by
  classical
  obtain ⟨v, hv, h⟩ := hFlip
  have hReject : ¬ acceptsTrapColor measured color flip (color v) := by
    intro hAcc
    exact Bool.noConfusion (h.symm.trans (hAcc v hv rfl))
  cases hColor : color v <;> rw [hColor] at hReject <;> simp only [Fintype.sum_bool, if_neg hReject, add_zero, zero_add] <;>
    split_ifs <;> norm_num

end QSampVerif.TrapCopy
