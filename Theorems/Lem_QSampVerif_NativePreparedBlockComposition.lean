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

omit [Fintype J] [DecidableEq J] in
/-- Independence of each set of coordinates separately implies
independence of their union, even for a correlated residual state. -/
theorem SupportedAwayFrom.union {A B : Set (Fin n)} {f : QState n}
    (hA : SupportedAwayFrom A f) (hB : SupportedAwayFrom B f) : SupportedAwayFrom (A ∪ B) f := by
  intro x y h
  let z (i : Fin n) := if i ∈ A then y i else x i
  apply (hA x z (fun i hi => (if_neg hi).symm)).trans
  apply hB z y
  intro i hi
  by_cases ha : i ∈ A
  · exact if_pos ha
  · exact (if_neg ha).trans (h i (fun hu => hu.elim ha hi))

omit [Fintype J] [DecidableEq J] in
theorem SupportedAwayFrom.of_subset {A B : Set (Fin n)} {f : QState n}
    (h : SupportedAwayFrom B f) (hSubset : A ⊆ B) : SupportedAwayFrom A f :=
  fun x y hab => h x y (fun i hi => hab i (fun ha => hi (hSubset ha)))

omit [DecidableEq J] in
/-- The selected forest product reads exactly its selected physical
packet coordinates, regardless of the other original leaves. -/
theorem forestSelectedProduct_within {copies width : J → ℕ}
    (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin n)
    (select : (Σ j, Fin (copies j)) → Prop)
    (columns : ∀ j, Fin (copies j) → (Fin (width j) → ZMod 2) → ℂ) :
    SupportedWithin (forestSelectedWires place select) (forestSelectedProduct place select columns) := by
  intro x y h
  unfold forestSelectedProduct
  apply Finset.prod_congr rfl
  intro a ha
  unfold forestColumn
  apply congrArg (columns a.1 a.2)
  have he : (fun j => x (place ⟨a.1,a.2,j⟩)) = (fun j => y (place ⟨a.1,a.2,j⟩)) := by
    funext j
    exact h _ ⟨⟨a.1,a.2,j⟩,(Finset.mem_filter.mp ha).2,rfl⟩
  exact congrArg (fun w => (PauliBinary.bitsEquiv (width a.1)).symm w) he

omit [Fintype J] [DecidableEq J] in
/-- Disjoint sets of original leaves have disjoint physical supports
because they use the same injective original placement. -/
theorem forestSelectedWires_disjoint {copies width : J → ℕ}
    (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin n)
    (left right : (Σ j, Fin (copies j)) → Prop) (h : ∀ a, left a → ¬right a) :
    Disjoint (forestSelectedWires place left) (forestSelectedWires place right) := by
  apply Set.disjoint_left.mpr
  rintro w ⟨a,ha,he⟩ ⟨b,hb,hf⟩
  have hab := place.injective (he.trans hf.symm)
  subst b
  exact h _ ha hb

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

/-- Process independent prepared blocks while retaining a fixed
prepared factor on disjoint wires. The measured residue still ignores
the fixed wires and every active wire required by the continuation. -/
theorem fold_preparedBlockProduct_fixed
    (W : J → Set (Fin n)) (active fixedW : Set (Fin n)) (fixed : QState n)
    (seed result : J → QState n) (act : J → QState n → QState n)
    (hDisjoint : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hFixedDisjoint : ∀ j, Disjoint fixedW (W j))
    (hFixed : SupportedWithin fixedW fixed)
    (hSeed : ∀ i, SupportedWithin (W i) (seed i))
    (hResult : ∀ i, SupportedWithin (W i) (result i))
    (hStep : ∀ i (external : QState n), SupportedAwayFrom (W i) external →
      ∃ ρ : QState n, SupportedWithin (W i) ρ ∧ SupportedAwayFrom active ρ ∧
        act i (fun x => seed i x * external x) = fun x => result i x * (ρ x * external x))
    (schedule : List J) (hNodup : schedule.Nodup) (done : Finset J)
    (hDone : ∀ j ∈ schedule, j ∉ done) (history : QState n)
    (hHistory : SupportedAwayFrom active history)
    (hFixedHistory : SupportedAwayFrom fixedW history)
    (hPending : ∀ j, j ∉ done → SupportedAwayFrom (W j) history) :
    ∃ residual : QState n, SupportedAwayFrom active residual ∧ SupportedAwayFrom fixedW residual ∧
      (∀ j, j ∉ done ∪ schedule.toFinset → SupportedAwayFrom (W j) residual) ∧
      schedule.foldl (fun f j => act j f) (fun x => fixed x * preparedBlockProduct done seed result history x) =
        (fun x => fixed x * preparedBlockProduct (done ∪ schedule.toFinset) seed result residual x) := by
  let ι : J ↪ J ⊕ Unit := ⟨Sum.inl,Sum.inl_injective⟩
  let W' : J ⊕ Unit → Set (Fin n) := Sum.elim W (fun _ => fixedW)
  let seed' : J ⊕ Unit → QState n := Sum.elim seed (fun _ => fixed)
  let result' : J ⊕ Unit → QState n := Sum.elim result (fun _ => fixed)
  let act' : J ⊕ Unit → QState n → QState n := Sum.elim act (fun _ => id)
  let folded := schedule.map ι
  have hMem (s : Finset J) (j : J) : Sum.inl j ∈ s.map ι ↔ j ∈ s := by
    simp [ι]
  have hOff (s : Finset J) : Sum.inr () ∉ s.map ι := by
    simp [ι]
  have hUnion : done.map ι ∪ folded.toFinset = (done ∪ schedule.toFinset).map ι := by
    ext a
    cases a with
    | inl j => simp [folded,ι]
    | inr u => simp [folded,ι]
  have hShape (s : Finset J) (ρ : QState n) :
      preparedBlockProduct (s.map ι) seed' result' ρ = fun x => fixed x * preparedBlockProduct s seed result ρ x := by
    funext x
    unfold preparedBlockProduct
    rw [Fintype.prod_sum_type]
    simp only [Fintype.prod_unique,seed',result',Sum.elim_inl,Sum.elim_inr,hMem,ite_self]
    ac_rfl
  have hDisjoint' (i j : J ⊕ Unit) (h : i ≠ j) : Disjoint (W' i) (W' j) := by
    rcases i with i | i <;> rcases j with j | j
    · exact hDisjoint i j (fun he => h (congrArg Sum.inl he))
    · exact (hFixedDisjoint i).symm
    · exact hFixedDisjoint j
    · exact (h (congrArg Sum.inr (Subsingleton.elim i j))).elim
  have hSeed' (i : J ⊕ Unit) : SupportedWithin (W' i) (seed' i) := by
    rcases i with i | i
    · exact hSeed i
    · exact hFixed
  have hResult' (i : J ⊕ Unit) : SupportedWithin (W' i) (result' i) := by
    rcases i with i | i
    · exact hResult i
    · exact hFixed
  have hStep' (i : J ⊕ Unit) (ext : QState n) (h : SupportedAwayFrom (W' i) ext) :
      ∃ ρ : QState n, SupportedWithin (W' i) ρ ∧ SupportedAwayFrom active ρ ∧
        act' i (fun x => seed' i x * ext x) = fun x => result' i x * (ρ x * ext x) := by
    rcases i with i | i
    · exact hStep i ext h
    · refine ⟨1,fun _ _ _ => rfl,fun _ _ _ => rfl,?_⟩
      funext x
      change fixed x * ext x = fixed x * ((1 : ℂ) * ext x)
      rw [one_mul]
  have hDone' (i : J ⊕ Unit) (h : i ∈ folded) : i ∉ done.map ι := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact fun h => hDone j hj ((hMem done j).mp h)
  have hPending' (i : J ⊕ Unit) (h : i ∉ done.map ι) : SupportedAwayFrom (W' i) history := by
    rcases i with i | i
    · exact hPending i (fun hIn => h ((hMem done i).mpr hIn))
    · exact hFixedHistory
  obtain ⟨residual,hActive,hNext,hFold⟩ := fold_preparedBlockProduct W' active seed' result' act'
    hDisjoint' hSeed' hResult' hStep' folded (hNodup.map ι.injective) (done.map ι) hDone' history hHistory hPending'
  rw [hUnion] at hNext hFold
  have hRetired := hNext (.inr ()) (hOff _)
  have hOther (j : J) (hj : j ∉ done ∪ schedule.toFinset) : SupportedAwayFrom (W j) residual :=
    hNext (.inl j) (fun h => hj ((hMem _ j).mp h))
  rw [hShape,hShape] at hFold
  dsimp only [folded] at hFold
  rw [List.foldl_map] at hFold
  exact ⟨residual,hActive,hRetired,hOther,hFold⟩

end

end QSampVerif.Distillation
