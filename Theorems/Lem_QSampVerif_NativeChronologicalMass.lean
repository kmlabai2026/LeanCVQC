import Theorems.Lem_QSampVerif_NativeSharedCoreTrajectory

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1900000

namespace QSampVerif.NativeFixedTranscript

open scoped Classical

/-- A finite schedule can use a different report alphabet on every turn.
If every reachable step preserves mass after summing its reports, the
whole chronological fold preserves mass over the Cartesian report space. -/
theorem chronologicalFold_mass {σ : Type} (weight : σ → ℝ)
    (n : ℕ) (reports : Fin n → Type) [∀ i, Fintype (reports i)]
    (advance : ∀ i, reports i → σ → σ) (invariant : Fin (n+1) → σ → Prop)
    (initial : σ) (hInitial : invariant 0 initial)
    (hStep : ∀ (i : Fin n) s, invariant i.castSucc s →
      (∑ a : reports i, weight (advance i a s)) = weight s ∧
        ∀ a : reports i, invariant i.succ (advance i a s)) :
    (∑ raw : ∀ i, reports i, weight ((List.ofFn fun i => advance i (raw i)).foldl (fun s f => f s) initial)) =
      weight initial := by
  induction n generalizing initial with
  | zero =>
    rw [Fintype.sum_unique]
    simp
  | succ n ih =>
    let E := Fin.consEquiv reports
    let finish (raw : ∀ i, reports i) := weight ((List.ofFn fun i => advance i (raw i)).foldl (fun s f => f s) initial)
    have hSplit (a : reports 0) (later : ∀ i : Fin n, reports i.succ) : finish (E (a,later)) =
        weight ((List.ofFn fun i => advance i.succ (later i)).foldl (fun s f => f s) (advance 0 a initial)) := by
      simp only [finish,List.ofFn_succ,List.foldl_cons,E,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    change (∑ raw, finish raw) = weight initial
    rw [← Equiv.sum_comp E finish,Fintype.sum_prod_type]
    calc
      _ = ∑ a : reports 0, weight (advance 0 a initial) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [show (∑ later : ∀ i : Fin n, reports i.succ, finish (E (a,later))) = _ from
          Finset.sum_congr rfl (fun later _ => hSplit a later)]
        let B (i : Fin n) := reports i.succ
        let move (i : Fin n) := advance i.succ
        let I (i : Fin (n+1)) := invariant i.succ
        exact ih B move I (advance 0 a initial) ((hStep 0 initial hInitial).2 a) (fun i s hs => hStep i.succ s hs)
      _ = _ := (hStep 0 initial hInitial).1

end QSampVerif.NativeFixedTranscript
