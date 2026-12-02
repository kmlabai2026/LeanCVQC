import Theorems.Lem_QSampVerif_ParallelEncryptedBell

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace QSampVerif.CCZInjection

open TrapCode PauliBinary
open scoped Matrix Classical

/-- Consume the prescribed Bell pair at the front, then its successor, keeping
the original physical X/Z label of each pair and all live amplitudes. -/
noncomputable def sequentialBellReads {Ref : Type*} (v : ℕ) :
    (n : ℕ) → ((Fin n → BellRecord v) → Ref → ℂ) → (Fin n → BellRecord v) → Ref → ℂ
  | 0, ψ, _, r => ψ Fin.elim0 r
  | n + 1, ψ, raw, r => sequentialBellReads v n
      (fun a => measureRawPair (fun x z s => ψ (Fin.cons (x,z) a) s) (raw 0)) (Fin.tail raw) r

/-- Factoring the parallel Bell row into its true chronological X/Z pair order
leaves exactly the same amplitudes, including arbitrary entangled references. -/
theorem sequentialBellReads_eq_measureRawPairs {Ref : Type*} (v : ℕ) (n : ℕ)
    (ψ : (Fin n → BellRecord v) → Ref → ℂ) (raw : Fin n → BellRecord v) (r : Ref) :
    sequentialBellReads v n ψ raw r = measureRawPairs v n ψ raw r := by
  induction n with
  | zero =>
    simp only [sequentialBellReads, measureRawPairs, Fin.prod_univ_zero, one_mul]
    have h (a : Fin 0 → Report v) : (fun i => (a i, (raw i).2 + a i)) = Fin.elim0 :=
      funext fun i => i.elim0
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun, pow_zero, one_nsmul]
  | succ n ih =>
    rw [sequentialBellReads, ih]
    let D : ℂ := plusTrapScale (Positions v)
    let s (a : Fin n → Report v) := ∏ i, D * PauliBinary.sign ((raw i.succ).1 ⬝ᵥ a i)
    let L (x : Report v) := D * PauliBinary.sign ((raw 0).1 ⬝ᵥ x)
    let P (x : Report v) (a : Fin n → Report v) :=
      ψ (Fin.cons (x,(raw 0).2 + x) (fun i => (a i, (raw i.succ).2 + a i))) r
    let H (a : Fin (n+1) → Report v) : ℂ :=
      (∏ i : Fin (n+1), D * PauliBinary.sign ((raw i).1 ⬝ᵥ a i)) *
        ψ (fun i => (a i, (raw i).2 + a i)) r
    let E := Fin.consEquiv (fun _ : Fin (n+1) => Report v)
    change (∑ a : Fin n → Report v, s a * (D * ∑ x : Report v,
      PauliBinary.sign ((raw 0).1 ⬝ᵥ x) * P x a)) = ∑ a, H a
    have hTail (x : Report v) (a : Fin n → Report v) :
        (fun i : Fin (n+1) => ((E (x,a) i, (raw i).2 + E (x,a) i) : BellRecord v)) =
          Fin.cons (α := fun _ : Fin (n+1) => BellRecord v)
            (x,(raw 0).2 + x) (fun i => (a i, (raw i.succ).2 + a i)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [E, Fin.consEquiv]
    have hH (x : Report v) (a : Fin n → Report v) : H (E (x,a)) = (L x * s a) * P x a := by
      unfold H
      rw [hTail, Fin.prod_univ_succ]
      rfl
    rw [← Equiv.sum_comp E H, Fintype.sum_prod_type]
    simp only [hH, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro a _
    unfold L
    ring

/-- A physical relabeling of pairs keeps its complete Bell amplitude. This
allows the explicit split order of a controlled gadget to be used in the
literal sequential replay. -/
theorem measureRawPairs_relabel {Ref : Type*} (v n : ℕ) (e : Equiv.Perm (Fin n))
    (ψ : (Fin n → BellRecord v) → Ref → ℂ) (raw : Fin n → BellRecord v) (r : Ref) :
    measureRawPairs v n ψ raw r =
      measureRawPairs v n (fun a s => ψ (a ∘ e.symm) s) (raw ∘ e) r := by
  let E : (Fin n → Report v) ≃ (Fin n → Report v) :=
    Equiv.arrowCongr e.symm (Equiv.refl _)
  let coefficient (a : Fin n → Report v) (i : Fin n) :=
    plusTrapScale (Positions v) * PauliBinary.sign ((raw i).1 ⬝ᵥ a i)
  let words (a : Fin n → Report v) (i : Fin n) := (a i, (raw i).2 + a i)
  unfold measureRawPairs
  refine Fintype.sum_equiv E _ _ fun a => ?_
  change (∏ i, coefficient a i) * ψ (words a) r =
    (∏ i, coefficient a (e i)) * ψ ((words a ∘ e) ∘ e.symm) r
  rw [Equiv.prod_comp e (coefficient a)]
  have h : (words a ∘ e) ∘ e.symm = words a := by
    funext i
    simp
  rw [h]

end QSampVerif.CCZInjection
