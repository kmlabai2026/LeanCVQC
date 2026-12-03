import Theorems.Lem_QSampVerif_MBQCByRowMatrix
import Theorems.Lem_QSampVerif_PauliSecrecy

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity PauliBinary
open scoped Matrix Classical

noncomputable section

def terminalFrameX {n : ℕ} (keys : Fin n → RealCopyWireKey) : Fin n → ZMod 2 := fun i => (keys i).1

def terminalFrameZ {n : ℕ} (keys : Fin n → RealCopyWireKey) : Fin n → ZMod 2 :=
  fun i => downgradePhase (keys i).1 (keys i).2

private theorem terminalPauli_matrix {n : ℕ} (keys : Fin n → RealCopyWireKey) :
    terminalPauli keys = (xString (terminalFrameX keys)).toMatrix * (zString (terminalFrameZ keys)).toMatrix := by
  unfold terminalPauli
  rw [← rowTensor_mul]
  congr 1
  · ext a b
    simp only [rowTensor,Matrix.of_apply,xString,Stabilizer.PauliString.toMatrix]
    change (∏ i, (pauliX ^ (keys i).1.val) (a i) (b i)) = Complex.I ^ (0 : ℕ) *
      ∏ i, (if terminalFrameX keys i = 1 then Stabilizer.Pauli.X else Stabilizer.Pauli.I).mat (a i) (b i)
    rw [pow_zero,one_mul]
    apply Finset.prod_congr rfl
    intro i _
    change (pauliX ^ (keys i).1.val) (a i) (b i) = (if (keys i).1 = 1 then Stabilizer.Pauli.X else Stabilizer.Pauli.I).mat (a i) (b i)
    have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h (keys i).1 with hx | hx <;> simp [hx,ZMod.val_one,Stabilizer.Pauli.mat]
  · ext a b
    simp only [rowTensor,Matrix.of_apply,zString,Stabilizer.PauliString.toMatrix]
    change (∏ i, (pauliZ ^ (terminalFrameZ keys i).val) (a i) (b i)) = Complex.I ^ (0 : ℕ) *
      ∏ i, (if terminalFrameZ keys i = 1 then Stabilizer.Pauli.Z else Stabilizer.Pauli.I).mat (a i) (b i)
    rw [pow_zero,one_mul]
    apply Finset.prod_congr rfl
    intro i _
    have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h (terminalFrameZ keys i) with hz | hz <;> simp [hz,ZMod.val_one,Stabilizer.Pauli.mat]

/-- The physical terminal downgrade applies the original X word and the
classically recorded Z word to the full jointly prepared state. -/
theorem terminalPauli_amplitude {n : ℕ} (keys : Fin n → RealCopyWireKey) (ψ : QState n) (a : Fin n → ZMod 2) :
    (terminalPauli keys *ᵥ ψ) (bitsOfZMod a) =
      sign (terminalFrameZ keys ⬝ᵥ (a + terminalFrameX keys)) * ψ (bitsOfZMod (a + terminalFrameX keys)) := by
  simp only [Matrix.mulVec,dotProduct]
  rw [← (bitsEquiv n).sum_comp]
  simp only [bitsEquiv_apply,terminalPauli_matrix,← binaryPad_entry,binaryPad,Matrix.of_apply]
  rw [Finset.sum_eq_single (a + terminalFrameX keys)]
  · rw [if_pos rfl]
    rfl
  · intro b _ h
    rw [if_neg h,zero_mul]
  · simp

end

end QSampVerif
