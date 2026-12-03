import Theorems.Lem_QSampVerif_NativeFourForestSelection

set_option autoImplicit false

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

section

variable {n : ℕ} {J : Type} [Fintype J] [DecidableEq J]

/-- An amplitude depends only on the indicated physical wires. -/
def SupportedWithin (W : Set (Fin n)) (f : QState n) : Prop :=
  ∀ x y, (∀ w ∈ W, x w = y w) → f x = f y

theorem SupportedWithin.away_of_disjoint {W V : Set (Fin n)} {f : QState n}
    (hf : SupportedWithin W f) (h : Disjoint W V) : SupportedAwayFrom V f := by
  intro x y hxy
  exact hf x y (fun w hw => hxy w (fun hv => Set.disjoint_left.mp h hw hv))

theorem SupportedAwayFrom.mul {V : Set (Fin n)} {f g : QState n}
    (hf : SupportedAwayFrom V f) (hg : SupportedAwayFrom V g) :
    SupportedAwayFrom V (fun x => f x * g x) := by
  intro x y hxy
  change f x * g x = f y * g y
  rw [hf x y hxy,hg x y hxy]

/-- The physical product with the completed blocks taken at their output
boundary and the other blocks at their original prepared boundary. -/
def preparedBlockProduct (done : Finset J) (seed result : J → QState n)
    (history : QState n) : QState n := fun x =>
  (∏ j, if j ∈ done then result j x else seed j x) * history x

/-- Independent original resource blocks may be processed in any order
without changing untouched factors. Each block retains its whole measured
residue. The accumulated residue ignores the used target support and
every block still awaiting processing. -/
theorem fold_preparedBlockProduct
    (W : J → Set (Fin n)) (active : Set (Fin n))
    (seed result : J → QState n) (act : J → QState n → QState n)
    (hDisjoint : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hSeed : ∀ i, SupportedWithin (W i) (seed i))
    (hResult : ∀ i, SupportedWithin (W i) (result i))
    (hStep : ∀ i (external : QState n), SupportedAwayFrom (W i) external →
      ∃ ρ : QState n, SupportedWithin (W i) ρ ∧ SupportedAwayFrom active ρ ∧
        act i (fun x => seed i x * external x) = fun x => result i x * (ρ x * external x))
    (schedule : List J) (hNodup : schedule.Nodup) (done : Finset J)
    (hDone : ∀ j ∈ schedule, j ∉ done) (history : QState n)
    (hHistory : SupportedAwayFrom active history)
    (hPending : ∀ j, j ∉ done → SupportedAwayFrom (W j) history) :
    ∃ residual : QState n, SupportedAwayFrom active residual ∧
      (∀ j, j ∉ done ∪ schedule.toFinset → SupportedAwayFrom (W j) residual) ∧
      schedule.foldl (fun f j => act j f) (preparedBlockProduct done seed result history) =
        preparedBlockProduct (done ∪ schedule.toFinset) seed result residual := by
  induction schedule generalizing done history with
  | nil =>
      exact ⟨history,hHistory,by simpa using hPending,by simp⟩
  | cons i is ih =>
      have hi : i ∉ done := hDone i (List.mem_cons_self ..)
      let others (x : Qubits n) : ℂ :=
        ∏ j ∈ Finset.univ.erase i, if j ∈ done then result j x else seed j x
      let external : QState n := fun x => others x * history x
      have hOthers : SupportedAwayFrom (W i) others := by
        intro x y hxy
        apply Finset.prod_congr rfl
        intro j hj
        have hji := (Finset.mem_erase.mp hj).1
        by_cases hd : j ∈ done
        · simp only [if_pos hd]
          exact (hResult j).away_of_disjoint (hDisjoint j i hji) x y hxy
        · simp only [if_neg hd]
          exact (hSeed j).away_of_disjoint (hDisjoint j i hji) x y hxy
      have hBefore : preparedBlockProduct done seed result history = fun x => seed i x * external x := by
        funext x
        unfold preparedBlockProduct external others
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),if_neg hi,mul_assoc]
      obtain ⟨ρ,hWithin,hρ,hAct⟩ := hStep i external (hOthers.mul (hPending i hi))
      let after := fun x => ρ x * history x
      have hAfter : act i (preparedBlockProduct done seed result history) =
          preparedBlockProduct (insert i done) seed result after := by
        rw [hBefore,hAct]
        funext x
        unfold preparedBlockProduct external others after
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),if_pos (Finset.mem_insert_self ..)]
        have hp : (∏ j ∈ Finset.univ.erase i, if j ∈ insert i done then result j x else seed j x) =
            ∏ j ∈ Finset.univ.erase i, if j ∈ done then result j x else seed j x := by
          apply Finset.prod_congr rfl
          intro j hj
          simp only [Finset.mem_insert,(Finset.mem_erase.mp hj).1,false_or]
        rw [hp]
        ac_rfl
      have hRest : ∀ j ∈ is, j ∉ insert i done := by
        intro j hj he
        rcases Finset.mem_insert.mp he with e | hd
        · subst j
          exact (List.nodup_cons.mp hNodup).1 hj
        · exact hDone j (List.mem_cons_of_mem _ hj) hd
      have hAfterPending : ∀ j, j ∉ insert i done → SupportedAwayFrom (W j) after := by
        intro j hj
        have hne : i ≠ j := fun h => hj (h ▸ Finset.mem_insert_self ..)
        exact (hWithin.away_of_disjoint (hDisjoint i j hne)).mul (hPending j (fun h => hj (Finset.mem_insert_of_mem h)))
      have hSet : insert i done ∪ is.toFinset = done ∪ (i::is).toFinset := by
        ext j
        simp
      obtain ⟨residual,hRes,hResPending,hFold⟩ :=
        ih (List.nodup_cons.mp hNodup).2 (insert i done) hRest after (hρ.mul hHistory) hAfterPending
      rw [hSet] at hResPending hFold
      exact ⟨residual,hRes,hResPending,by rw [List.foldl_cons,hAfter,hFold]⟩

end

end QSampVerif.Distillation
