import Theorems.Lem_QSampVerif_NativeMBQCOriginalTerminalSelection
import Theorems.Lem_QSampVerif_MBQCMeasuredKeyReindex

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

namespace QSampVerif

open QAlgorithms PauliBinary NativeFixedTranscript
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev RowKey (I : Type*) := I → ZMod 2 × ZMod 2
private abbrev RowBits (I : Type*) := I → Bool
private abbrev Word (n : ℕ) := Fin n → ZMod 2

private def rowWord (I : Type*) [Fintype I] : RowBits I ≃ Word (Fintype.card I) :=
  Equiv.arrowCongr (Fintype.equivFin I) (mbqcReportDecodeEquiv 0)

private def rowKeyWord (I : Type*) [Fintype I] : RowKey I ≃ Word (Fintype.card I) × Word (Fintype.card I) :=
  (Equiv.arrowCongr (Fintype.equivFin I) (Equiv.refl _)).trans (Equiv.arrowProdEquivProdArrow _ _ _)

/-- The actual downgraded binary Pauli pad on a set of terminal rows. -/
def mbqcTerminalRowPad {I : Type*} [Fintype I] (key : RowKey I) : Matrix (RowBits I) (RowBits I) ℂ :=
  rowTensor fun i => pauliX ^ (key i).1.val * pauliZ ^ (key i).2.val

private theorem rowPad_entry (x z : ZMod 2) (a b : Bool) :
    (pauliX ^ x.val * pauliZ ^ z.val) a b =
      if mbqcReportDecodeEquiv 0 b = mbqcReportDecodeEquiv 0 a + x then
        PauliBinary.sign (z * mbqcReportDecodeEquiv 0 b) else 0 := by
  have hZero : mbqcReportDecodeEquiv 0 false = 0 := by decide
  have hOne : mbqcReportDecodeEquiv 0 true = 1 := by decide
  have hBit : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  rcases hBit x with rfl | rfl <;> rcases hBit z with rfl | rfl <;> cases a <;> cases b <;>
    simp [hZero,hOne,pauliX,pauliZ,Matrix.mul_apply,PauliBinary.sign,ZMod.val_one,show (1 : ZMod 2)+1 = 0 by decide]

private theorem rowPad_sign_sum {I : Type*} [Fintype I] (z : I → ZMod 2) :
    PauliBinary.sign (∑ i, z i) = ∏ i, PauliBinary.sign (z i) := by
  refine Finset.induction_on Finset.univ ?_ ?_
  · simp [PauliBinary.sign_zero]
  · intro i s hi ih
    rw [Finset.sum_insert hi, Finset.prod_insert hi, PauliBinary.sign_add, ih]

private theorem mbqcTerminalRowPad_word {I : Type*} [Fintype I] (key : RowKey I) :
    mbqcTerminalRowPad key =
      (binaryPad (rowKeyWord I key).1 (rowKeyWord I key).2).submatrix (rowWord I) (rowWord I) := by
  ext a b
  let bit := mbqcReportDecodeEquiv 0
  let e := Fintype.equivFin I
  change (∏ i, (pauliX ^ (key i).1.val * pauliZ ^ (key i).2.val) (a i) (b i)) =
    if (fun j => bit (b (e.symm j))) = (fun j => bit (a (e.symm j)) + (key (e.symm j)).1) then
      PauliBinary.sign (∑ j, (key (e.symm j)).2 * bit (b (e.symm j))) else 0
  have hEq : ((fun j => bit (b (e.symm j))) = (fun j => bit (a (e.symm j)) + (key (e.symm j)).1)) ↔
      ∀ i, bit (b i) = bit (a i) + (key i).1 := by
    constructor
    · intro h i
      simpa only [Equiv.symm_apply_apply] using congrFun h (e i)
    · intro h
      exact funext fun j => h (e.symm j)
  rw [Equiv.sum_comp e.symm (fun i => (key i).2 * bit (b i)),rowPad_sign_sum]
  simp_rw [rowPad_entry]
  by_cases h : ∀ i, bit (b i) = bit (a i) + (key i).1
  · rw [if_pos (hEq.mpr h)]
    apply Finset.prod_congr rfl
    intro i _
    exact if_pos (h i)
  · rw [if_neg (fun he => h (hEq.mp he))]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Averaging the actual binary pad on discarded terminal rows is an exact
partial trace, with the surviving rows and an arbitrary reference intact. -/
theorem mbqcTerminalRowPad_average {I R : Type*} [Fintype I] [Fintype R] [DecidableEq R]
    (ρ : Matrix (RowBits I × R) (RowBits I × R) ℂ) :
    (Fintype.card (RowKey I) : ℂ)⁻¹ •
      (∑ key : RowKey I, let P := mbqcTerminalRowPad key ⊗ₖ (1 : Matrix R R ℂ)
        P * ρ * Pᴴ) =
      Matrix.of fun a b => if a.1 = b.1 then (Fintype.card (RowBits I) : ℂ)⁻¹ *
        ∑ x : RowBits I, ρ (x,a.2) (x,b.2) else 0 := by
  let W := rowWord I
  let E := rowKeyWord I
  let e := W.prodCongr (Equiv.refl R)
  let τ := ρ.submatrix e.symm e.symm
  let average (k : Word (Fintype.card I) × Word (Fintype.card I)) :=
    let P := binaryPad k.1 k.2 ⊗ₖ (1 : Matrix R R ℂ)
    P * τ * Pᴴ
  have hρ : ρ = τ.submatrix e e := by simp [τ,Matrix.submatrix_submatrix]
  have hTerm (k : RowKey I) :
      (mbqcTerminalRowPad k ⊗ₖ (1 : Matrix R R ℂ)) * ρ *
        (mbqcTerminalRowPad k ⊗ₖ (1 : Matrix R R ℂ))ᴴ = (average (E k)).submatrix e e := by
    rw [mbqcTerminalRowPad_word]
    let P := binaryPad (E k).1 (E k).2 ⊗ₖ (1 : Matrix R R ℂ)
    change P.submatrix e e * ρ * (P.submatrix e e)ᴴ = (P * τ * Pᴴ).submatrix e e
    rw [hρ,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  simp_rw [hTerm]
  rw [Equiv.sum_comp E (fun k => (average k).submatrix e e),Fintype.card_congr E,
    Fintype.card_prod,Nat.cast_mul,← pow_two,← one_div,Fintype.sum_prod_type]
  ext a b
  have hEntry := congrArg (fun M => M (e a) (e b)) (pauli_one_time_pad_secrecy τ)
  simp only [Matrix.smul_apply,Matrix.sum_apply,Matrix.of_apply,Matrix.submatrix_apply] at hEntry ⊢
  change (1 / (Fintype.card (Word (Fintype.card I)) : ℂ)^2) •
      (∑ x : Word (Fintype.card I), ∑ z : Word (Fintype.card I), average (x,z) (e a) (e b)) =
      (if W a.1 = W b.1 then 1 / (Fintype.card (Word (Fintype.card I)) : ℂ) *
        ∑ x : Word (Fintype.card I), τ (x,a.2) (x,b.2) else 0) at hEntry
  simp only [W.injective.eq_iff] at hEntry
  have hSum : (∑ x : Word (Fintype.card I), τ (x,a.2) (x,b.2)) =
      ∑ x : RowBits I, ρ (x,a.2) (x,b.2) := by
    rw [← Equiv.sum_comp W (fun x => τ (x,a.2) (x,b.2))]
    apply Finset.sum_congr rfl
    intro x _
    change ρ (e.symm (e (x,a.2))) (e.symm (e (x,b.2))) = _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rw [hSum] at hEntry
  rw [Fintype.card_congr W,← one_div]
  exact hEntry

/-- After the terminal pads are averaged, the discarded rows contribute
only independent basis labels to the physical ciphertext operator.
The full reduced operator on the surviving rows and reference remains. -/
theorem mbqcTerminalRowPad_discardedResidual {I R O : Type*}
    [Fintype I] [Fintype R] [DecidableEq R]
    (ρ : Matrix (RowBits I × R) (RowBits I × R) ℂ) (G : Matrix O (RowBits I × R) ℂ) :
    let σ := Matrix.of fun a b : R => ∑ x : RowBits I, ρ (x,a) (x,b)
    (Fintype.card (RowKey I) : ℂ)⁻¹ •
      (∑ key : RowKey I, let P := mbqcTerminalRowPad key ⊗ₖ (1 : Matrix R R ℂ)
        G * (P * ρ * Pᴴ) * Gᴴ) =
      ∑ x : RowBits I, let K := discardedResourceResidual G x
        K * σ * Kᴴ := by
  intro σ
  let T (k : RowKey I) := let P := mbqcTerminalRowPad k ⊗ₖ (1 : Matrix R R ℂ)
    P * ρ * Pᴴ
  have hT : (Fintype.card (RowKey I) : ℂ)⁻¹ • (∑ key : RowKey I, T key) =
      (Fintype.card (RowBits I) : ℂ)⁻¹ • ((1 : Matrix (RowBits I) (RowBits I) ℂ) ⊗ₖ σ) := by
    rw [mbqcTerminalRowPad_average]
    ext a b
    change (if a.1 = b.1 then (Fintype.card (RowBits I) : ℂ)⁻¹ * σ a.2 b.2 else 0) =
      (Fintype.card (RowBits I) : ℂ)⁻¹ * ((1 : Matrix (RowBits I) (RowBits I) ℂ) a.1 b.1 * σ a.2 b.2)
    rw [Matrix.one_apply]
    split <;> simp
  change (Fintype.card (RowKey I) : ℂ)⁻¹ • (∑ k, G * T k * Gᴴ) = _
  calc
    _ = G * ((Fintype.card (RowKey I) : ℂ)⁻¹ • ∑ k, T k) * Gᴴ := by
      rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
    _ = _ := by
      rw [hT,← Matrix.smul_kronecker,discardedResourceResidual_reconstruct]
      simp only [Complex.ofReal_natCast]

end

end QSampVerif
