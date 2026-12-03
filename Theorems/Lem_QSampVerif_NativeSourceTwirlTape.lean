import Theorems.Lem_QSampVerif_HNNativeTwirlChannels

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

/-- Each twirl family can read its needed prefix from one fixed-width
private tape shared by all family variants. -/
def nativeTwirlTapePrefix (j : Fin 19) (bits : Qubits 19) : Qubits j.val :=
  fun i => bits ⟨i.val, i.isLt.trans j.isLt⟩

def nativeTwirlOuterTapeWord (n : ℕ) (j : Fin 19) (usePauli : Bool) (bits : Qubits 19) :
    Layered (regularTagWidth n) :=
  nativeTwirlOuterWord n j usePauli (nativeTwirlTapePrefix j bits)

private def nativeTwirlTapeSplit (j : Fin 19) : Qubits 19 ≃ Qubits j.val × Qubits (19 - j.val) :=
  let e : Fin 19 ≃ Fin (j.val + (19 - j.val)) :=
    finCongr (Nat.add_sub_of_le (Nat.le_of_lt j.isLt)).symm
  (Equiv.arrowCongr (e.trans finSumFinEquiv.symm) (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ Bool)

theorem nativeTwirlTapeSplit_prefix (j : Fin 19) (bits : Qubits 19) :
    (nativeTwirlTapeSplit j bits).1 = nativeTwirlTapePrefix j bits := by
  funext i
  rfl

/-- Uniform independent fixed-width coins give exactly the paper's
variable-length twirl average. The unused suffix is summed out. -/
theorem nativeTwirlOuterTape_average (n : ℕ) (j : Fin 19) (b : Bool)
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    ((1 / 2 : ℝ) ^ 19) • (∑ tape : Qubits 19, nativeWordChannel (nativeTwirlOuterTapeWord n j b tape) ρ) =
      sourceTwirlPrefix (nativeTwirlGenerator n) j.val (if b then nativeTwirlGenerator n j.val ρ else ρ) := by
  let e := nativeTwirlTapeSplit j
  let G (t : Qubits j.val) := nativeWordChannel (nativeTwirlOuterWord n j b t) ρ
  have hSplit :
      (∑ tape : Qubits 19, nativeWordChannel (nativeTwirlOuterTapeWord n j b tape) ρ) =
        ∑ q : Qubits j.val × Qubits (19 - j.val), G q.1 := by
    apply Fintype.sum_equiv e
    intro a
    simp only [G, nativeTwirlOuterTapeWord, e, nativeTwirlTapeSplit_prefix]
  rw [hSplit, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Qubits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  simp only [← Finset.smul_sum]
  have hScale : ((1 / 2 : ℝ) ^ 19) * (2 : ℝ) ^ (19 - j.val) = (1 / 2 : ℝ) ^ j.val := by
    calc
      _ = (((1 / 2 : ℝ) ^ j.val) * ((1 / 2 : ℝ) ^ (19 - j.val))) * (2 : ℝ) ^ (19 - j.val) := by
        rw [← pow_add, Nat.add_sub_of_le j.isLt.le]
      _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num
  simp only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, Nat.cast_ofNat, smul_smul, hScale]
  exact nativeTwirlOuter_average n j b ρ

end QSampVerif.HNTest
