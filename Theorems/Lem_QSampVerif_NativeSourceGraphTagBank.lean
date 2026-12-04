import Theorems.Lem_QSampVerif_NativeSourceTagTapeSchedule
import Theorems.Lem_QSampVerif_RSPHonestTagPlacement

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms NativeMeasurement
open scoped Matrix Kronecker Classical

variable (r : ℕ) [NeZero r]

private def nativeSourceBankGraphIndex : RSPTagVertex r ≃ NativeSourceUnreadBank (r*r) 0 :=
  (rspTagVertexOrder r).trans {
    toFun := fun i => ⟨i,Nat.zero_le _⟩
    invFun := Subtype.val
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- Pull the independently supplied tag qubits away from the computation
coordinates, in the original row-major order of both the banks and graph vertices. -/
def nativeSourceGraphTagBasis : (NativeSourceUnreadBank (r*r) 0 → Qubits 9) ≃
    ((RSPTagVertex r × Fin 8 → Bool) × (RSPTagVertex r → Bool)) where
  toFun x := (fun p => x (nativeSourceBankGraphIndex r p.1) p.2.succ,
    fun v => x (nativeSourceBankGraphIndex r v) 0)
  invFun x i := let v := (nativeSourceBankGraphIndex r).symm i
    Fin.cons (x.2 v) (fun j => x.1 (v,j))
  left_inv x := by
    funext i j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp only [Fin.cons_zero, Fin.cons_succ, Equiv.apply_symm_apply]
  right_inv x := by
    apply Prod.ext
    · funext ⟨v,i⟩
      simp only [Fin.cons_succ, Equiv.symm_apply_apply]
    · funext v
      simp only [Fin.cons_zero, Equiv.symm_apply_apply]

/-- Reindex a product of every original nine-qubit bank, retaining the
entire computation input as a separate factor and all tag ports intact. -/
theorem nativeSourceGraphTagBasis_product (bank : Fin (r*r) → Matrix (Qubits 9) (Qubits 9) ℂ)
    (site : RSPTagVertex r → Fin 9 → Matrix Bool Bool ℂ)
    (hBank : ∀ v x y, bank (rspTagVertexOrder r v) x y = ∏ j, site v j (x j) (y j)) :
    let E := nativeSourceGraphTagBasis r
    let G : Matrix (RSPTagVertex r × Fin 8 → Bool) (RSPTagVertex r × Fin 8 → Bool) ℂ :=
      Matrix.of fun x y => ∏ p : RSPTagVertex r × Fin 8, site p.1 p.2.succ (x p) (y p)
    let A : Matrix (RSPTagVertex r → Bool) (RSPTagVertex r → Bool) ℂ :=
      Matrix.of fun x y => ∏ v, site v 0 (x v) (y v)
    (nativeSourceUnreadBankInput bank 0).submatrix E.symm E.symm = G ⊗ₖ A := by
  intro E G A
  ext ⟨x,u⟩ ⟨y,w⟩
  let e := nativeSourceBankGraphIndex r
  let g (i : NativeSourceUnreadBank (r*r) 0) := bank i.val (E.symm (x,u) i) (E.symm (y,w) i)
  change (∏ i, g i) = (∏ p : RSPTagVertex r × Fin 8, site p.1 p.2.succ (x p) (y p)) * ∏ v, site v 0 (u v) (w v)
  rw [← Equiv.prod_comp e g]
  have hOrder :
      (∏ p : RSPTagVertex r × Fin 8, site p.1 p.2.succ (x p) (y p)) =
        ∏ v : RSPTagVertex r, ∏ j : Fin 8, site v j.succ (x (v,j)) (y (v,j)) :=
    Fintype.prod_prod_type _
  rw [hOrder]
  have hEntry (v : RSPTagVertex r) : g (e v) =
      site v 0 (u v) (w v) * ∏ j : Fin 8, site v j.succ (x (v,j)) (y (v,j)) := by
    have hu : E.symm (x,u) (e v) = Fin.cons (u v) (fun j => x (v,j)) := by
      change Fin.cons (α := fun _ => Bool) (u (e.symm (e v))) (fun j => x (e.symm (e v),j)) = _
      rw [Equiv.symm_apply_apply]
    have hw : E.symm (y,w) (e v) = Fin.cons (w v) (fun j => y (v,j)) := by
      change Fin.cons (α := fun _ => Bool) (w (e.symm (e v))) (fun j => y (e.symm (e v),j)) = _
      rw [Equiv.symm_apply_apply]
    change bank (rspTagVertexOrder r v) _ _ = _
    rw [hBank, hu, hw, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  simp only [hEntry, Finset.prod_mul_distrib]
  exact mul_comm _ _

end QSampVerif.HNTest.NativeLabel
