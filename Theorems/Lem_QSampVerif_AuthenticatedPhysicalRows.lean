import Theorems.Lem_QSampVerif_HonestAuthenticatedRegister
import Theorems.Lem_QSampVerif_RealCopyCompiledReadout

set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private abbrev BlockSize (v : ℕ) := 3 * 7 ^ v

/-- Read the original physical row label in the selected trap block chart. -/
def physicalRowReport {v rows physical : ℕ} (locate : Fin rows × Fin (BlockSize v) ≃ Fin physical)
    (x : Qubits physical) : RegisterBasis v rows :=
  fun i => trapBankRowChart locate x i ∘ (finProdFinEquiv : Positions v ≃ Fin (BlockSize v))

/-- Lift the exact authenticated physical masks into the row keys used by the
literal native raw-report interpreter. -/
def physicalRegisterKey {v rows physical : ℕ} (locate : Fin rows × Fin (BlockSize v) ≃ Fin physical)
    (k : RegisterKeys v rows) : Fin physical → RealCopyWireKey :=
  selectedTrapRowKey locate (Function.Embedding.refl (Fin rows))
    (fun i => (flatTrapReport (k i).x, flatTrapReport (k i).z))

/-- Encode all retained logical data in the public physical row chart. -/
noncomputable def physicalRegisterEncoding {v rows physical : ℕ}
    (locate : Fin rows × Fin (BlockSize v) ≃ Fin physical) (π : Equiv.Perm (Positions v)) :
    Matrix (Qubits physical) (Qubits rows) ℂ :=
  (rowTensor (fun _ : Fin rows => trapBlockEncodingMatrix v (flatTrapPermutation π))).submatrix
    (trapBankRowChart locate) id

private theorem cipherBasis_as_matrix (v : ℕ) (π : Equiv.Perm (Positions v)) (k : Pad (Positions v))
    (b : Bool) (a : Report v) :
    cipherBasis v π k b a =
      (Distillation.wordPadMatrix (flatTrapReport k.x,flatTrapReport k.z) *
        trapBlockEncodingMatrix v (flatTrapPermutation π)) (flatTrapReport a) b := by
  unfold cipherBasis
  rw [encrypt_encodeWithTraps_flat, Matrix.mulVec_mulVec]
  change (∑ c : Bool, _ * (if c = b then 1 else 0)) = _
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The logical instruction model and the native physical row adapter use
the same authenticated encoding for every logical state and reference basis
entry. In particular this applies after arbitrary prior accepted reports. -/
theorem encodeRegister_physical_rows {Ref : Type*} {v rows physical : ℕ}
    (locate : Fin rows × Fin (BlockSize v) ≃ Fin physical) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v rows) (ψ : Qubits rows → Ref → ℂ) (r : Ref) :
    (fun x => encodeRegister v rows π k ψ (physicalRowReport locate x) r) =
      realCopyRowPad (physicalRegisterKey locate k) *ᵥ (physicalRegisterEncoding locate π *ᵥ fun y => ψ y r) := by
  let chart := trapBankRowChart locate
  let P (i : Fin rows) := Distillation.wordPadMatrix (flatTrapReport (k i).x, flatTrapReport (k i).z)
  let E := trapBlockEncodingMatrix v (flatTrapPermutation π)
  have hPad : realCopyRowPad (physicalRegisterKey locate k) = (rowTensor P).submatrix chart chart := by
    exact selectedTrapRowKey_matrix locate (Function.Embedding.refl (Fin rows)) _
  rw [hPad, Matrix.mulVec_mulVec, physicalRegisterEncoding, Matrix.submatrix_mul_equiv, rowTensor_mul]
  funext x
  have hChart (i : Fin rows) : flatTrapReport (physicalRowReport locate x i) = chart x i := by
    funext j
    let e : Positions v ≃ Fin (BlockSize v) := finProdFinEquiv
    change chart x i (e (e.symm j)) = chart x i j
    rw [Equiv.apply_symm_apply]
  unfold encodeRegister
  simp only [cipherBasis_as_matrix, hChart]
  rfl

/-- An arbitrary authenticated logical branch may be fed directly to the
literal native physical-layer theorem, retaining its original pad keys. -/
theorem encodeRegister_compiled_readout {v rows n : ℕ}
    (locate : Fin rows × Fin (BlockSize v) ≃ Fin (n+2)) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v rows) (ψ : Qubits rows → ℂ) (c : Layered n) (slots : ℕ)
    (hSlots : (brickworkCompiledStrips c).length ≤ slots)
    (reports : ℕ → RealCopyColumnRecord (n+2)) (raw : Qubits (n+2)) :
    let run := runRealCopyCompiled c slots (physicalRegisterKey locate k) reports
    let input := fun x => encodeRegister v rows π k (fun y (_ : Unit) => ψ y) (physicalRowReport locate x) ()
    ‖(run.2 *ᵥ input) raw‖ ^ 2 =
      ((2 : ℝ) ^ (n+2))⁻¹ ^ (8 * slots) *
        ‖runLayered (brickworkPaddedCircuit c) (physicalRegisterEncoding locate π *ᵥ ψ)
          (realCopyDecodeOutput run.1 raw)‖ ^ 2 := by
  dsimp only
  rw [encodeRegister_physical_rows]
  exact runRealCopyCompiled_readout c slots hSlots (physicalRegisterKey locate k) reports
    (physicalRegisterEncoding locate π *ᵥ ψ) raw

end QSampVerif.TrapCode
