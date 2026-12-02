import Theorems.Lem_QSampVerif_DistillationOuterResidual
import Theorems.Lem_QSampVerif_TrapCodeHomomorphism
import Mathlib.LinearAlgebra.Matrix.Permutation

set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix MatrixOrder ComplexOrder

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Both (n : ℕ) (S : Type*) := Word n × (Word n × S)

private theorem add_self_word {n : ℕ} (x : Word n) : x + x = 0 := by
  funext i
  exact (by decide : ∀ z : ZMod 2, z + z = 0) (x i)

/-- Coordinatewise CNOT on two designated endpoint blocks, with every other
live block and the entire ciphertext memory in the spectator basis. -/
def terminalCNOTBasis (n : ℕ) (S : Type*) : Equiv.Perm (Both n S) where
  toFun x := (x.1, (x.2.1 + x.1, x.2.2))
  invFun x := (x.1, (x.2.1 + x.1, x.2.2))
  left_inv x := by simp [add_assoc, add_self_word]
  right_inv x := by simp [add_assoc, add_self_word]

/-- Exact physical two-block CNOT in its designated endpoint coordinates. -/
def terminalCNOTMatrix (n : ℕ) (S : Type*) [DecidableEq S] : Matrix (Both n S) (Both n S) ℂ :=
  (terminalCNOTBasis n S).permMatrix ℂ

theorem terminalCNOTMatrix_isometry (n : ℕ) (S : Type*) [Fintype S] [DecidableEq S] :
    (terminalCNOTMatrix n S)ᴴ * terminalCNOTMatrix n S = 1 := by
  unfold terminalCNOTMatrix
  rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

theorem terminalCNOTMatrix_unitary (n : ℕ) (S : Type*) [Fintype S] [DecidableEq S] :
    terminalCNOTMatrix n S * (terminalCNOTMatrix n S)ᴴ = 1 :=
  mul_eq_one_comm.mp (terminalCNOTMatrix_isometry n S)

/-- The key update is bijective on the original two independently uniform pads. -/
def terminalCNOTKeyEquiv (n : ℕ) : Equiv.Perm (TrapCode.Pad (Fin n) × TrapCode.Pad (Fin n)) where
  toFun p := TrapCode.cnotPadUpdate p.1 p.2
  invFun p := TrapCode.cnotPadUpdate p.1 p.2
  left_inv p := by
    rcases p with ⟨⟨ax,az⟩,⟨bx,bz⟩⟩
    simp [TrapCode.cnotPadUpdate, add_assoc, add_self_word]
  right_inv p := by
    rcases p with ⟨⟨ax,az⟩,⟨bx,bz⟩⟩
    simp [TrapCode.cnotPadUpdate, add_assoc, add_self_word]

/-- Place the prescribed two pads and common trap permutation on two words
of an arbitrary amplitude, leaving every other register unchanged. -/
noncomputable def terminalPairEncrypt {n : ℕ} {S : Type*} (π : Equiv.Perm (Fin n))
    (p : TrapCode.Pad (Fin n) × TrapCode.Pad (Fin n)) (ψ : Both n S → ℂ) : Both n S → ℂ :=
  fun x => TrapCode.encryptPair π p.1 p.2 (fun a b t => ψ (a,(b,t))) x.1 x.2.1 x.2.2

/-- Physical CNOT and the paper's classical key update agree exactly, even
when the blocks are entangled with the rest of the gadget and memory. -/
theorem terminalCNOTMatrix_encrypt {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (π : Equiv.Perm (Fin n)) (p : TrapCode.Pad (Fin n) × TrapCode.Pad (Fin n)) (ψ : Both n S → ℂ) :
    terminalCNOTMatrix n S *ᵥ terminalPairEncrypt π p ψ =
      terminalPairEncrypt π (terminalCNOTKeyEquiv n p) (terminalCNOTMatrix n S *ᵥ ψ) := by
  unfold terminalCNOTMatrix
  rw [Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec]
  funext x
  exact TrapCode.cnot_encryptPair π p.1 p.2 (fun a b t => ψ (a,(b,t))) x.1 x.2.1 x.2.2

/-- Applying the free final CNOT to a ciphertext-level component preserves its
form. The beforehand residual is conjugated by the same public CNOT, and
the two verifier keys receive their exact bijective update. -/
theorem terminalCNOT_after_outer {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (π : Equiv.Perm (Fin n)) (p : TrapCode.Pad (Fin n) × TrapCode.Pad (Fin n)) (ψ : Both n S → ℂ)
    (A : Matrix (Both n S) (Both n S) ℂ) (hA : IsKrausContraction A) :
    let U := terminalCNOTMatrix n S
    let Aout := U * A * Uᴴ
    U *ᵥ (A *ᵥ terminalPairEncrypt π p ψ) =
      Aout *ᵥ terminalPairEncrypt π (terminalCNOTKeyEquiv n p) (U *ᵥ ψ) ∧
      IsKrausContraction Aout := by
  dsimp only
  let U := terminalCNOTMatrix n S
  let Aout := U * A * Uᴴ
  have hU := terminalCNOTMatrix_isometry n S
  have hU' := terminalCNOTMatrix_unitary n S
  refine ⟨?_, IsKrausContraction.mul _ _ (IsKrausContraction.mul _ _ hU.le hA) ?_⟩
  · rw [← terminalCNOTMatrix_encrypt, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    change (U * A) *ᵥ terminalPairEncrypt π p ψ = (Aout * U) *ᵥ terminalPairEncrypt π p ψ
    have he : Aout * U = U * A := by
      dsimp only [Aout]
      rw [Matrix.mul_assoc (U * A), hU, Matrix.mul_one]
    rw [he]
  · unfold IsKrausContraction
    rw [Matrix.conjTranspose_conjTranspose, hU']

end QSampVerif.Distillation
