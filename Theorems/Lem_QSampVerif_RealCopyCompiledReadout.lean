import Theorems.Lem_QSampVerif_RealCopyCompiledRun

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- At the final computational measurement, the retained X exponents are the
only keys needed to decode the raw row bits. -/
def realCopyDecodeOutput {rows : ℕ} (key : Fin rows → RealCopyWireKey) (raw : Qubits rows) :
    Qubits rows := fun i => xor (raw i) (decide ((key i).1 = 1))

private noncomputable def wireOutputPhase (k : RealCopyWireKey) (b : Bool) : ℂ :=
  if b then eighthRoot ^ k.2.val else 1

private theorem wireOutputPhase_norm (k : RealCopyWireKey) (b : Bool) : ‖wireOutputPhase k b‖ = 1 := by
  cases b <;> simp [wireOutputPhase, eighthRoot_norm]

private theorem wirePad_entry (k : RealCopyWireKey) (a b : Bool) :
    realCopyWirePad k a b =
      if b = xor a (decide (k.1 = 1)) then wireOutputPhase k b else 0 := by
  obtain ⟨x, t⟩ := k
  have hx : x = 0 ∨ x = 1 := by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hx with rfl | rfl <;> cases a <;> cases b <;>
    simp [realCopyWirePad, padXT, pauliX, gateT, eighthRoot, wireOutputPhase,
      Matrix.diagonal_pow, Matrix.mul_apply, ZMod.val_one]

private theorem rowPad_entry {rows : ℕ} (key : Fin rows → RealCopyWireKey) (raw clear : Qubits rows) :
    realCopyRowPad key raw clear =
      if clear = realCopyDecodeOutput key raw then ∏ i, wireOutputPhase (key i) (clear i) else 0 := by
  classical
  unfold realCopyRowPad rowTensor
  rw [Matrix.of_apply]
  split
  · rename_i he
    simp only [wirePad_entry, he, realCopyDecodeOutput, if_true]
  · rename_i he
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact (wirePad_entry _ _ _).trans (if_neg hi)

/-- The phase components of the retained X/T pad leave the decoded
computational basis law unchanged. -/
theorem realCopyRowPad_readout {rows : ℕ} (key : Fin rows → RealCopyWireKey)
    (φ : QState rows) (raw : Qubits rows) :
    ‖(realCopyRowPad key).mulVec φ raw‖ ^ 2 = ‖φ (realCopyDecodeOutput key raw)‖ ^ 2 := by
  classical
  let z := realCopyDecodeOutput key raw
  have hNorm : ‖∏ i, wireOutputPhase (key i) (z i)‖ = 1 := by
    simp only [Complex.norm_prod, wireOutputPhase_norm, Finset.prod_const_one]
  have h : (realCopyRowPad key).mulVec φ raw =
      (∏ i, wireOutputPhase (key i) (z i)) * φ z := by
    simp only [Matrix.mulVec, dotProduct, rowPad_entry, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, z]
  rw [h, norm_mul, hNorm, one_mul]

/-- Each specified raw branch of the complete real copy has exactly the same
decoded output law as the original circuit, multiplied by its fixed branch
probability. This equality also holds for unnormalized initial amplitudes. -/
theorem runRealCopyCompiled_readout {n : ℕ} (c : Layered n) (slots : ℕ)
    (hSlots : (brickworkCompiledStrips c).length ≤ slots)
    (key : Fin (n + 2) → RealCopyWireKey) (record : ℕ → RealCopyColumnRecord (n + 2))
    (ψ : QState (n + 2)) (raw : Qubits (n + 2)) :
    let r := runRealCopyCompiled c slots key record
    ‖r.2.mulVec ((realCopyRowPad key).mulVec ψ) raw‖ ^ 2 =
      ((2 : ℝ) ^ (n + 2))⁻¹ ^ (8 * slots) *
        ‖runLayered (brickworkPaddedCircuit c) ψ (realCopyDecodeOutput r.1 raw)‖ ^ 2 := by
  obtain ⟨a, ha, h⟩ := runRealCopyCompiled_apply c slots hSlots key record ψ
  dsimp only at h ⊢
  rw [h, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ha, realCopyRowPad_readout]

end QSampVerif
