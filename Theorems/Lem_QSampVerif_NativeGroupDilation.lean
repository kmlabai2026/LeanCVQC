import Theorems.Lem_QSampVerif_NativeFiniteChoice
import Theorems.Lem_QSampVerif_RegularRepresentationStability
import Definitions.QSampVerif_ExtendedPauli

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice
open scoped Matrix

theorem selectorScale_pow_twice (k : ℕ) : selectorScale ^ (2 * k) = (((2 : ℝ) ^ k)⁻¹ : ℂ) := by
  rw [pow_mul]
  have h : selectorScale ^ 2 = (2 : ℂ)⁻¹ := by
    unfold selectorScale
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  simp [h, inv_pow]

def nativeGroupDilation {G : Type*} [Group G] {n k : ℕ}
    (labels : Qubits (2 * k) ≃ G × G) (word : G → Layered n) : Layered (NativeFiniteChoice.width n (2 * k)) :=
  uniformDilation (2 * k) (fun y => word ((labels y).2 * (labels y).1⁻¹))

/-- The literal native prepare-and-select circuit realizes the full regular
basis Gowers–Hatami isometry with both finite group registers. -/
theorem nativeGroupDilation_run {G : Type*} [Group G] [Fintype G] {n k : ℕ}
    (labels : Qubits (2 * k) ≃ G × G) (hCard : Fintype.card G = 2 ^ k)
    (word : G → Layered n) (f : G → Matrix (Qubits n) (Qubits n) ℂ)
    (hf : ∀ g v, runLayered (word g) v = f g *ᵥ v) (ψ : QState n) :
    runLayered (nativeGroupDilation labels word) (state (2 * k) (blankLabels (2 * k) ψ)) =
      state (2 * k) (fun y a => (groupDilation f *ᵥ ψ) (labels y, a)) := by
  rw [nativeGroupDilation, uniformDilation_run]
  congr 1
  funext y a
  rw [hf, Pi.smul_apply, groupDilation_mulVec_entry, hCard, Nat.cast_pow, Nat.cast_ofNat, selectorScale_pow_twice]
  simp [Complex.real_smul, smul_eq_mul, Complex.ofReal_inv]

theorem nativeGroupDilation_numInstr_le {G : Type*} [Group G] {n k : ℕ}
    (labels : Qubits (2 * k) ≃ G × G) (word : G → Layered n) (size : ℕ)
    (hSize : ∀ g, numInstr (word g) ≤ size) :
    numInstr (nativeGroupDilation labels word) ≤ 2 * k + 152 ^ (2 * k) * (size + 1) :=
  uniformDilation_numInstr_le _ _ size (fun _ => hSize _)

theorem extendedPauli_tag_card (n : ℕ) : Fintype.card (ExtendedPauli n) = 2 ^ (2 + 3 * n) := by
  rw [ExtendedPauli.card, pow_add, pow_mul]
  rfl

noncomputable def extendedPauliDilationLabels (n : ℕ) : Qubits (2 * (2 + 3 * n)) ≃ ExtendedPauli n × ExtendedPauli n :=
  Fintype.equivOfCardEq (by rw [Fintype.card_prod, extendedPauli_tag_card, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, Nat.mul_comm 2, pow_mul, pow_two])

end QSampVerif
