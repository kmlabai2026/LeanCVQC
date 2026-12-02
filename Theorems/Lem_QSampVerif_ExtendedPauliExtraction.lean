import Definitions.QSampVerif_ExtendedPauli
import Theorems.Lem_QSampVerif_ExactPauliExtraction

set_option autoImplicit false

namespace QSampVerif.ExtendedPauli

open QAlgorithms QAlgorithms.Stabilizer PauliBinary
open scoped Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2

private theorem bit_add (a b : ZMod 2) :
    decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by decide +revert

private theorem basisWord_add {n : ℕ} (a b : Word n) :
    bitsOfZMod (a + b) = fun i => xor (bitsOfZMod a i) (bitsOfZMod b i) := by
  funext i
  exact bit_add (a i) (b i)

private theorem basisWord_zero (n : ℕ) : bitsOfZMod (0 : Word n) = fun _ => false := by
  funext i
  rfl

private def twiceBit : ZMod 2 →+ ZMod 4 where
  toFun a := if a = 0 then 0 else 2
  map_zero' := rfl
  map_add' := by decide

private theorem twiceBit_product (a b : ZMod 2) :
    twiceBit (a * b) = ((2 * ((decide (a = 1) && decide (b = 1)).toNat) : ℕ) : ZMod 4) := by
  decide +revert

private theorem twiceBit_pairing {n : ℕ} (a b : Word n) :
    twiceBit (a ⬝ᵥ b) = ∑ i, ((2 * ((bitsOfZMod a i && bitsOfZMod b i).toNat) : ℕ) : ZMod 4) := by
  unfold dotProduct
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => twiceBit_product _ _

variable {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]

private theorem central_twiceBit (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hCentral : ρ (central n 2) = -1) (a : ZMod 2) :
    ρ (central n (twiceBit a)) = sign a • (1 : Matrix D D ℂ) := by
  by_cases ha : a = 0
  · subst a
    change ρ 1 = sign 0 • (1 : Matrix D D ℂ)
    rw [map_one, sign_zero, one_smul]
  · have hb : a = 1 := (show a = 0 ∨ a = 1 from by decide +revert).resolve_left ha
    subst a
    change ρ (central n 2) = sign 1 • (1 : Matrix D D ℂ)
    rw [hCentral, sign_one, neg_one_smul]

private theorem xWord_inv {n : ℕ} (a : Qubits n) : (xWord a)⁻¹ = xWord a := by
  apply inv_eq_of_mul_eq_one_right
  rw [xWord_mul]
  have h : (fun i => xor (a i) (a i)) = fun _ => false := by funext i; cases a i <;> rfl
  rw [h]
  rfl

private theorem zWord_inv {n : ℕ} (a : Qubits n) : (zWord a)⁻¹ = zWord a := by
  apply inv_eq_of_mul_eq_one_right
  rw [zWord_mul]
  have h : (fun i => xor (a i) (a i)) = fun _ => false := by funext i; cases a i <;> rfl
  rw [h]
  rfl

/-- On a sector where the central square acts as minus identity, the actual
extended Pauli group representation has the exact X/Z extraction relations. -/
def toExactPauli (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdjoint : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1) :
    ExactPauliRepresentation n D where
  X x := ρ (xWord (bitsOfZMod x))
  Z z := ρ (zWord (bitsOfZMod z))
  X_zero := by rw [basisWord_zero]; exact map_one ρ
  Z_zero := by rw [basisWord_zero]; exact map_one ρ
  X_add x y := by rw [basisWord_add, ← xWord_mul, map_mul]
  Z_add x y := by rw [basisWord_add, ← zWord_mul, map_mul]
  X_adjoint x := by rw [hAdjoint, xWord_inv]
  Z_adjoint z := by rw [hAdjoint, zWord_inv]
  Z_X z x := by
    rw [← map_mul, zWord_mul_xWord, ← twiceBit_pairing, map_mul,
      central_twiceBit ρ hCentral, Matrix.smul_mul, Matrix.one_mul, map_mul]

theorem extract_XZ_isometry (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdjoint : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1) :
    (toExactPauli ρ hAdjoint hCentral).extractᴴ *
      (toExactPauli ρ hAdjoint hCentral).extract = 1 :=
  (toExactPauli ρ hAdjoint hCentral).extract_isometry

end QSampVerif.ExtendedPauli
