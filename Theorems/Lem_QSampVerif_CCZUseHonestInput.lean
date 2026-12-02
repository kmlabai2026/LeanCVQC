import Theorems.Lem_QSampVerif_CCZUseComplexChronology
import Theorems.Lem_QSampVerif_HonestAuthenticatedRegister

set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms

/-- Split a basis word at the boundary between independent resources and the live register. -/
def registerAppendBasis (m n : ℕ) (A : Type*) :
    (Fin (m+n) → A) ≃ (Fin m → A) × (Fin n → A) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl A)).trans
    (Equiv.sumArrowEquivProdArrow _ _ A)

private theorem registerAppendBasis_left {m n : ℕ} {A : Type*} (a : Fin (m+n) → A) :
    (registerAppendBasis m n A a).1 = a ∘ Fin.castAdd n := rfl

private theorem registerAppendBasis_right {m n : ℕ} {A : Type*} (a : Fin (m+n) → A) :
    (registerAppendBasis m n A a).2 = a ∘ Fin.natAdd m := rfl

/-- A newly supplied independently encoded resource tensored with a possibly
entangled data register is the single composite register encoding. -/
theorem encodeRegister_append {Ref : Type*} (v m n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v (m+n)) (χ : Qubits m → ℂ) (ψ : Qubits n → Ref → ℂ)
    (a : RegisterBasis v (m+n)) (r : Ref) :
    encodeRegister v (m+n) π k (fun x t =>
      χ ((registerAppendBasis m n Bool x).1) * ψ ((registerAppendBasis m n Bool x).2) t) a r =
      encodeRegister v m π (k ∘ Fin.castAdd n) (fun x (_ : Unit) => χ x) (a ∘ Fin.castAdd n) () *
        encodeRegister v n π (k ∘ Fin.natAdd m) ψ (a ∘ Fin.natAdd m) r := by
  classical
  let S := registerAppendBasis m n Bool
  unfold encodeRegister
  rw [← Equiv.sum_comp S.symm, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  let b := S.symm (x,y)
  have hS : S b = (x,y) := S.apply_symm_apply _
  have h1 : b ∘ Fin.castAdd n = x := by
    rw [← registerAppendBasis_left]
    exact congrArg Prod.fst hS
  have h2 : b ∘ Fin.natAdd m = y := by
    rw [← registerAppendBasis_right]
    exact congrArg Prod.snd hS
  change (∏ j, cipherBasis v π (k j) (b j) (a j)) * (χ (S b).1 * ψ (S b).2 r) = _
  rw [hS, ← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
  simp_rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  simp only [← Function.comp_apply (f := b), h1,h2]
  ac_rfl

end QSampVerif.TrapCode

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode

/-- The literal fresh CCZ magic state supplies the first three encrypted
blocks. The last three carry the current logical data and its reference. -/
theorem encodeNativeUseInput {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (initial : RegisterKeys v 6) (ψ : Bits → Ref → ℂ) (a : RegisterBasis v 6) (r : Ref) :
    encodeRegister v 6 π initial
      (fun y t => (magicState (y 0,y 1,y 2) : ℂ) * ψ (y 3,y 4,y 5) t) a r =
      encodeRegister v 3 π (initial ∘ Fin.castAdd 3)
        (fun y (_ : Unit) => (magicState (y 0,y 1,y 2) : ℂ)) (a ∘ Fin.castAdd 3) () *
      encodeRegister v 3 π (initial ∘ Fin.natAdd 3) (fun y t => ψ (y 0,y 1,y 2) t)
        (a ∘ Fin.natAdd 3) r := by
  exact encodeRegister_append v 3 3 π initial (fun y => (magicState (y 0,y 1,y 2) : ℂ))
    (fun y t => ψ (y 0,y 1,y 2) t) a r

end QSampVerif.CCZInjection
