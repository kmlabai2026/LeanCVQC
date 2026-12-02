import Theorems.Lem_QSampVerif_DistillationAdaptiveTwirl
import Theorems.Lem_QSampVerif_DistillationTreePads

set_option autoImplicit false

namespace QSampVerif.Distillation

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Density (A : Type*) := Matrix A A ℂ

/-- The total number of processed four-copy blocks, in bottom-up order. -/
def distillationRounds : ℕ → ℕ
  | 0 => 0
  | h + 1 => 4 * distillationRounds h + 1

private def appendPad {α : Type*} (k : ℕ) : ((Fin k → α) × α) ≃ (Fin (k + 1) → α) where
  toFun q := Fin.snoc q.1 q.2
  invFun q := (Fin.init q, q (Fin.last k))
  left_inv q := by
    apply Prod.ext
    · exact Fin.init_snoc (α := fun _ => α) q.2 q.1
    · exact Fin.snoc_last (α := fun _ => α) q.2 q.1
  right_inv := Fin.snoc_init_self

private def emptyPads (α : Type*) : Unit ≃ (Fin 0 → α) where
  toFun _ := Fin.elim0
  invFun _ := ()
  left_inv _ := rfl
  right_inv q := by funext j; exact Fin.elim0 j

/-- List the consumed pads chronologically: the four subtrees, then their parent. -/
def chronologicalConsumedPads (n : ℕ) :
    (h : ℕ) → ConsumedPads n h ≃ (Fin (distillationRounds h) → Key (3 * n))
  | 0 => emptyPads _
  | h + 1 => ((Equiv.piCongrRight (fun _ : Fin 4 => chronologicalConsumedPads n h)).trans
      ((Equiv.curry (Fin 4) (Fin (distillationRounds h)) (Key (3 * n))).symm.trans
        (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _)))).prodCongr (Equiv.refl _) |>.trans (appendPad _)

/-- Starting with the simultaneous uniform distribution over the actual leaf pads,
the adaptive accepted computation equals its Pauli-history expansion, with the root
pad retained. Each round of the plan may depend on its earlier raw reports. -/
theorem originalLeafPads_eq_adaptiveTwirl {n h : ℕ} {A R B C : Type*} [Fintype A] [Fintype R]
    (pattern : Fin n → Bool) (P : AdaptiveTwirlPlan (3 * n) A R B (distillationRounds h))
    (initial : Key n → Density A) (record : Key n → Density B →ₗ[ℂ] Density C) :
    let reindex := distillationTreePadEquiv pattern h
    let run := fun p : LeafPads n h =>
      let root := (reindex p).1
      let consumed := chronologicalConsumedPads n h (reindex p).2
      record root (P.physicalAt consumed (initial root))
    (Fintype.card (LeafPads n h) : ℂ)⁻¹ • (∑ p, run p) =
      (Fintype.card (Key n) : ℂ)⁻¹ •
        ∑ root : Key n, record root (P.twirled (initial root)) := by
  dsimp only
  let e := (distillationTreePadEquiv pattern h).trans
    ((Equiv.refl (Key n)).prodCongr (chronologicalConsumedPads n h))
  let f := fun r : Key n × (Fin (distillationRounds h) → Key (3 * n)) =>
    record r.1 (P.physicalAt r.2 (initial r.1))
  let d : ℂ := Fintype.card (Key (3 * n))
  let dRoot : ℂ := Fintype.card (Key n)
  have hCard : (Fintype.card (LeafPads n h) : ℂ) = dRoot * d ^ distillationRounds h := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow]
  change (Fintype.card (LeafPads n h) : ℂ)⁻¹ • (∑ p, f (e p)) = _
  rw [Equiv.sum_comp e f, Fintype.sum_prod_type, hCard, mul_inv_rev, mul_comm, ← smul_smul,
    Finset.smul_sum]
  apply congrArg (dRoot⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro root _
  simp only [f]
  rw [← map_sum, ← map_smul]
  apply congrArg (record root)
  have he := congrArg (fun L : Density A →ₗ[ℂ] Density B => L (initial root)) P.explicit_average_eq_twirled
  simpa only [LinearMap.smul_apply, LinearMap.sum_apply] using he

end QSampVerif.Distillation
