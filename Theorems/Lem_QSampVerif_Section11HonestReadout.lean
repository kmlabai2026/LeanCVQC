import Theorems.Lem_QSampVerif_Section11HonestResources

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private abbrev Block (v : ℕ) := 3 * 7 ^ v

theorem realCopyDecodeOutput_involutive {rows : ℕ} (k : Fin rows → RealCopyWireKey) (x : Qubits rows) :
    realCopyDecodeOutput k (realCopyDecodeOutput k x) = x := by
  funext j
  simp [realCopyDecodeOutput]

/-- Store all actual horizontal measurement reports while the preparation keys
and masks are fixed. Exactly eight columns are consumed per brickwork pair. -/
def honestColumnRecords {rows slots : ℕ} (prepared : Fin (8 * slots) → RealCopyColumnRecord rows)
    (actual : Fin (8 * slots) → Qubits rows) (column : ℕ) : RealCopyColumnRecord rows :=
  if h : column < 8 * slots then
    let j : Fin (8 * slots) := ⟨column,h⟩
    { prepared j with report := actual j }
  else
    { successorKey := fun _ => (0,0), mask := fun _ => 0, report := fun _ => false }

/-- Add all honest raw histories of the literal compiled physical evaluation.
The uniform branch prefactor cancels exactly, leaving the decoded Born law on
the selected initialized trap blocks. -/
theorem Section11ResourceBank.initialized_compiled_law {v zeros gadgets rows n : ℕ}
    (B : Section11ResourceBank v zeros gadgets)
    (locate : Fin rows × Fin (Block v) ≃ Fin (n+2)) (assign : Fin rows ↪ Fin zeros)
    (c : Layered n) (slots : ℕ) (hSlots : (brickworkCompiledStrips c).length ≤ slots)
    (prepared : Fin (8 * slots) → RealCopyColumnRecord (n+2)) (decoded : Qubits (n+2)) :
    let key := selectedTrapRowKey locate assign B.zeroRootKeys
    let input := fun x : Qubits (n+2) => ∏ i, B.target (.inl (assign i)) (trapBankRowChart locate x i)
    let state := selectedTrapZeroInput locate B.π
    (∑ reports : Fin (8 * slots) → Qubits (n+2),
      let run := runRealCopyCompiled c slots key (honestColumnRecords prepared reports)
      ‖(run.2 *ᵥ input) (realCopyDecodeOutput run.1 decoded)‖ ^ 2) =
      ‖runLayered (brickworkPaddedCircuit c) state decoded‖ ^ 2 := by
  dsimp only
  let key := selectedTrapRowKey locate assign B.zeroRootKeys
  let f := fun reports : Fin (8 * slots) → Qubits (n+2) =>
    let run := runRealCopyCompiled c slots key (honestColumnRecords prepared reports)
    ‖(run.2 *ᵥ (fun x : Qubits (n+2) => ∏ i, B.target (.inl (assign i)) (trapBankRowChart locate x i)))
      (realCopyDecodeOutput run.1 decoded)‖ ^ 2
  let out := ‖runLayered (brickworkPaddedCircuit c) (selectedTrapZeroInput locate B.π) decoded‖ ^ 2
  let denominator : ℝ := (2 : ℝ) ^ (n+2)
  have hEach (reports : Fin (8 * slots) → Qubits (n+2)) :
      f reports = denominator⁻¹ ^ (8 * slots) * out := by
    let run := runRealCopyCompiled c slots key (honestColumnRecords prepared reports)
    have h := B.initialized_compiled_readout locate assign c slots hSlots (honestColumnRecords prepared reports)
      (realCopyDecodeOutput run.1 decoded)
    dsimp only at h
    rw [realCopyDecodeOutput_involutive] at h
    exact h
  change (∑ reports, f reports) = out
  simp only [hEach, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  change denominator ^ (8 * slots) * (denominator⁻¹ ^ (8 * slots) * out) = out
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity : denominator ≠ 0), one_pow, one_mul]

end QSampVerif
