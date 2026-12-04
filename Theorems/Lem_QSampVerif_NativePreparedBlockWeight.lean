import Theorems.Lem_QSampVerif_NativePreparedBlockComposition
import Theorems.Lem_QSampVerif_InteractionProbabilities

set_option autoImplicit false

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

variable {n : ℕ} {J : Type} [Fintype J] [DecidableEq J]

/-- Sequential physical processing of disjoint prepared blocks
multiplies the incoming Born weight by their local conditional weights. -/
theorem fold_preparedBlockProduct_fixed_weight
    (W : J → Set (Fin n)) (active fixedW : Set (Fin n)) (fixed : QState n)
    (seed result : J → QState n) (act : J → QState n → QState n) (weight : J → ℝ)
    (hDisjoint : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hFixedDisjoint : ∀ j, Disjoint fixedW (W j)) (hFixed : SupportedWithin fixedW fixed)
    (hSeed : ∀ i, SupportedWithin (W i) (seed i)) (hResult : ∀ i, SupportedWithin (W i) (result i))
    (hStep : ∀ i (external : QState n), SupportedAwayFrom (W i) external →
      ∃ ρ : QState n, SupportedWithin (W i) ρ ∧ SupportedAwayFrom active ρ ∧
        act i (fun x => seed i x * external x) = fun x => result i x * (ρ x * external x))
    (hWeight : ∀ i (external : QState n), SupportedAwayFrom (W i) external →
      bornWeight (act i (fun x => seed i x * external x)) = weight i * bornWeight (fun x => seed i x * external x))
    (schedule : List J) (hNodup : schedule.Nodup) (done : Finset J)
    (hDone : ∀ j ∈ schedule, j ∉ done) (history : QState n)
    (hHistory : SupportedAwayFrom active history) (hFixedHistory : SupportedAwayFrom fixedW history)
    (hPending : ∀ j, j ∉ done → SupportedAwayFrom (W j) history) :
    let input := fun x => fixed x * preparedBlockProduct done seed result history x
    bornWeight (schedule.foldl (fun f j => act j f) input) = (schedule.map weight).prod * bornWeight input := by
  induction schedule generalizing done history with
  | nil => simp
  | cons i later ih =>
    intro input
    have hi : i ∉ done := hDone i (List.mem_cons_self ..)
    let others (x : Qubits n) := ∏ j ∈ Finset.univ.erase i, if j ∈ done then result j x else seed j x
    let external : QState n := fun x => fixed x * (others x * history x)
    have hOthers : SupportedAwayFrom (W i) others := by
      intro x y hxy
      apply Finset.prod_congr rfl
      intro j hj
      have hAway := hDisjoint j i (Finset.mem_erase.mp hj).1
      by_cases hd : j ∈ done
      · simp only [if_pos hd]
        exact (hResult j).away_of_disjoint hAway x y hxy
      · simp only [if_neg hd]
        exact (hSeed j).away_of_disjoint hAway x y hxy
    have hInput : input = fun x => seed i x * external x := by
      funext x
      unfold input preparedBlockProduct external others
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),if_neg hi]
      ac_rfl
    have hMass : bornWeight (act i input) = weight i * bornWeight input := by
      rw [hInput]
      exact hWeight i external ((hFixed.away_of_disjoint (hFixedDisjoint i)).mul (hOthers.mul (hPending i hi)))
    obtain ⟨after,hActive,hFixedAfter,hPendingAfter,hAfter⟩ :=
      fold_preparedBlockProduct_fixed W active fixedW fixed seed result act hDisjoint hFixedDisjoint hFixed hSeed hResult hStep
        [i] (List.nodup_singleton i) done (fun j hj => (List.mem_singleton.mp hj).symm ▸ hi)
        history hHistory hFixedHistory hPending
    have hInserted : done ∪ ([i] : List J).toFinset = insert i done := by
      ext j
      simp only [List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,false_or,or_comm]
    rw [hInserted] at hPendingAfter hAfter
    change act i input = _ at hAfter
    have hLater : ∀ j ∈ later, j ∉ insert i done := by
      intro j hj hIn
      rcases Finset.mem_insert.mp hIn with rfl | hOld
      · exact (List.nodup_cons.mp hNodup).1 hj
      · exact hDone j (List.mem_cons_of_mem _ hj) hOld
    change bornWeight (later.foldl (fun f j => act j f) (act i input)) = _
    rw [hAfter,ih (List.nodup_cons.mp hNodup).2 _ hLater after hActive hFixedAfter hPendingAfter,← hAfter,hMass]
    simp only [List.map_cons,List.prod_cons]
    ring

end QSampVerif.Distillation
