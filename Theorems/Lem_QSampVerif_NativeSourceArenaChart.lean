import Theorems.Lem_QSampVerif_NativeSourceMarkedBranchPlacement
import Theorems.Lem_QSampVerif_NativeMarkedKeepLayout

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout

/-- The embedding of the grown chart in the arena, with the two
placements agreeing exactly on the shared original prover coordinates. -/
structure NativeArenaChartExtension {n k m : ℕ} (core : Fin n ↪ Fin k) (live : Fin k ↪ Fin m)
    (chart : Fin (regularTagWidth n) ↪ Fin m) where
  ambient : Fin (regularTagWidth k) ↪ Fin m
  carried : (regularTagInputWire k).trans ambient = live
  selected : (retainedChartPlacement core).trans ambient = chart
  covers : ∀ j, j ∈ Set.range ambient ↔ j ∈ Set.range live ∨ j ∈ Set.range chart

noncomputable def nativeArenaChartExtension {n k m : ℕ} (core : Fin n ↪ Fin k) (live : Fin k ↪ Fin m)
    (chart : Fin (regularTagWidth n) ↪ Fin m) (hShared : (regularTagInputWire n).trans chart = core.trans live)
    (hFresh : ∀ u, u ∉ Set.range (regularTagInputWire n) → chart u ∉ Set.range live) :
    NativeArenaChartExtension core live chart := by
  classical
  let old := regularTagInputWire k
  let added := retainedChartPlacement core
  let eOld := Equiv.ofInjective old old.injective
  let eAdded := Equiv.ofInjective added added.injective
  let place (j : Fin (regularTagWidth k)) : Fin m :=
    if h : j ∈ Set.range old then live (eOld.symm ⟨j,h⟩)
    else chart (eAdded.symm ⟨j,(retainedChartPlacement_cover core j).resolve_left h⟩)
  have hOld (j : Fin k) : place (old j) = live j := by
    change (if h : old j ∈ Set.range old then _ else _) = _
    rw [dif_pos (show old j ∈ Set.range old from ⟨j,rfl⟩)]
    exact congrArg live (eOld.symm_apply_apply j)
  have hAdded (u : Fin (regularTagWidth n)) : place (added u) = chart u := by
    by_cases h : added u ∈ Set.range old
    · obtain ⟨j,rfl⟩ := (retainedChartPlacement_originalData_preimage core u).mp h
      change place (retainedChartPlacement core (regularTagInputWire n j)) = _
      rw [retainedChartPlacement_originalData,hOld]
      exact (congrArg (fun e : Fin n ↪ Fin m => e j) hShared).symm
    · change (if h : added u ∈ Set.range old then _ else _) = _
      rw [dif_neg h]
      exact congrArg chart (eAdded.symm_apply_apply u)
  have hInj : Function.Injective place := by
    intro a b hEq
    by_cases ha : a ∈ Set.range old
    · obtain ⟨a,rfl⟩ := ha
      by_cases hb : b ∈ Set.range old
      · obtain ⟨b,rfl⟩ := hb
        rw [hOld,hOld] at hEq
        exact congrArg old (live.injective hEq)
      · obtain ⟨u,rfl⟩ := (retainedChartPlacement_cover core b).resolve_left hb
        rw [hOld,hAdded] at hEq
        exact (hFresh u (fun h => hb ((retainedChartPlacement_originalData_preimage core u).mpr h)) ⟨a,hEq⟩).elim
    · obtain ⟨u,rfl⟩ := (retainedChartPlacement_cover core a).resolve_left ha
      by_cases hb : b ∈ Set.range old
      · obtain ⟨b,rfl⟩ := hb
        rw [hAdded,hOld] at hEq
        exact (hFresh u (fun h => ha ((retainedChartPlacement_originalData_preimage core u).mpr h)) ⟨b,hEq.symm⟩).elim
      · obtain ⟨v,rfl⟩ := (retainedChartPlacement_cover core b).resolve_left hb
        rw [hAdded,hAdded] at hEq
        exact congrArg added (chart.injective hEq)
  let ambient : Fin (regularTagWidth k) ↪ Fin m := ⟨place,hInj⟩
  refine ⟨ambient,Function.Embedding.ext hOld,Function.Embedding.ext hAdded,fun j => ?_⟩
  constructor
  · rintro ⟨u,rfl⟩
    rcases retainedChartPlacement_cover core u with ⟨v,rfl⟩ | ⟨v,rfl⟩
    · exact Or.inl ⟨v,(hOld v).symm⟩
    · exact Or.inr ⟨v,(hAdded v).symm⟩
  · rintro (⟨u,hu⟩ | ⟨u,hu⟩)
    · exact ⟨old u,(hOld u).trans hu⟩
    · exact ⟨added u,(hAdded u).trans hu⟩

/-- The live history in the arena is made up of the shared prover core
and the charts of the specific earlier retained attempts. -/
def nativeArenaChartSupport {n rounds extra k : ℕ} (live : Fin k ↪ Fin (arenaWidth n rounds extra))
    (used : Set (Fin rounds)) : Prop :=
  ∀ j, j ∈ Set.range live ↔ j ∈ Set.range (arenaCore n rounds extra) ∨
    ∃ i ∈ used, j ∈ Set.range ((defect n).data.trans (attemptPlacement n rounds extra i))

theorem nativeArenaChartSupport_core (n rounds extra : ℕ) :
    nativeArenaChartSupport (arenaCore n rounds extra) (∅ : Set (Fin rounds)) := by
  intro j
  simp

theorem nativeArenaChartSupport_tail {n rounds extra k : ℕ} {live : Fin k ↪ Fin (arenaWidth n rounds extra)}
    {used : Set (Fin rounds)} (h : nativeArenaChartSupport live used) (j : Fin extra) :
    arenaTail n rounds extra j ∉ Set.range live := by
  rw [h]
  rintro (⟨u,hu⟩ | ⟨i,_,u,hu⟩)
  · have hv : u.val = n+326*rounds+j.val := congrArg Fin.val hu
    omega
  · exact arenaTail_off_attempt n rounds extra i j ⟨(defect n).data u,hu⟩

theorem nativeArenaChartSupport_record {n rounds extra k : ℕ} {live : Fin k ↪ Fin (arenaWidth n rounds extra)}
    {used : Set (Fin rounds)} (h : nativeArenaChartSupport live used) (i : Fin rounds) (w : Fin (width n))
    (hw : w ∉ Set.range (defect n).data) : attemptPlacement n rounds extra i w ∉ Set.range live := by
  rw [h]
  have hCore : w ∉ Set.range (proverCore n) := fun ⟨u,hu⟩ => hw ⟨regularTagInputWire n u,hu⟩
  rintro (⟨u,hu⟩ | ⟨j,_,v,hv⟩)
  · exact hCore ⟨u,(attemptPlacement n rounds extra i).injective ((attemptPlacement_core n rounds extra i u).trans hu)⟩
  · by_cases hi : j = i
    · subst j
      exact hw ⟨v,(attemptPlacement n rounds extra i).injective hv⟩
    · have hAux : (defect n).data v ∉ Set.range (proverCore n) := by
        rintro ⟨u,hu⟩
        have he := (congrArg (attemptPlacement n rounds extra j) hu).trans hv
        exact hCore ⟨u,(attemptPlacement n rounds extra i).injective
          ((attemptPlacement_core n rounds extra i u).trans ((attemptPlacement_core n rounds extra j u).symm.trans he))⟩
      exact attemptPlacement_disjoint_ancillas n rounds extra j i hi _ _ hAux hCore hv

theorem nativeArenaChartSupport_fresh {n rounds extra k : ℕ} {live : Fin k ↪ Fin (arenaWidth n rounds extra)}
    {used : Set (Fin rounds)} (h : nativeArenaChartSupport live used) (i : Fin rounds) (hi : i ∉ used)
    (v : Fin (regularTagWidth n)) (hv : v ∉ Set.range (regularTagInputWire n)) :
    attemptPlacement n rounds extra i ((defect n).data v) ∉ Set.range live := by
  rw [h]
  have hAux : (defect n).data v ∉ Set.range (proverCore n) :=
    fun ⟨u,hu⟩ => hv ⟨u,(defect n).data.injective hu⟩
  rintro (⟨u,hu⟩ | ⟨j,hj,u,hu⟩)
  · exact hAux ⟨u,(attemptPlacement n rounds extra i).injective ((attemptPlacement_core n rounds extra i u).trans hu)⟩
  · by_cases huCore : u ∈ Set.range (regularTagInputWire n)
    · obtain ⟨q,rfl⟩ := huCore
      change attemptPlacement n rounds extra j (proverCore n q) = _ at hu
      exact hAux ⟨q,(attemptPlacement n rounds extra i).injective
        ((attemptPlacement_core n rounds extra i q).trans ((attemptPlacement_core n rounds extra j q).symm.trans hu))⟩
    · have hjAux : (defect n).data u ∉ Set.range (proverCore n) :=
        fun ⟨q,hq⟩ => huCore ⟨q,(defect n).data.injective hq⟩
      exact attemptPlacement_disjoint_ancillas n rounds extra j i (fun he => hi (he ▸ hj)) _ _ hjAux hAux hu

/-- Select the current chart in the literal arena while retaining
all earlier live coordinates. -/
noncomputable def nativeArenaChartExtension_attempt {n rounds extra k : ℕ} (core : Fin n ↪ Fin k)
    (live : Fin k ↪ Fin (arenaWidth n rounds extra)) (used : Set (Fin rounds))
    (hLive : nativeArenaChartSupport live used) (hCore : core.trans live = arenaCore n rounds extra)
    (i : Fin rounds) (hi : i ∉ used) :
    NativeArenaChartExtension core live ((defect n).data.trans (attemptPlacement n rounds extra i)) :=
  nativeArenaChartExtension core live _
    (Function.Embedding.ext (fun j => (attemptPlacement_core n rounds extra i j).trans
      (congrArg (fun e : Fin n ↪ Fin (arenaWidth n rounds extra) => e j) hCore).symm))
    (nativeArenaChartSupport_fresh hLive i hi)

theorem NativeArenaChartExtension.support {n rounds extra k : ℕ} {core : Fin n ↪ Fin k}
    {live : Fin k ↪ Fin (arenaWidth n rounds extra)} {used : Set (Fin rounds)} (hLive : nativeArenaChartSupport live used)
    {i : Fin rounds} (E : NativeArenaChartExtension core live ((defect n).data.trans (attemptPlacement n rounds extra i))) :
    nativeArenaChartSupport E.ambient (insert i used) := by
  intro j
  rw [E.covers,hLive]
  constructor
  · rintro ((hc | ⟨u,hu,h⟩) | hi)
    · exact Or.inl hc
    · exact Or.inr ⟨u,Set.mem_insert_of_mem i hu,h⟩
    · exact Or.inr ⟨i,Set.mem_insert i used,hi⟩
  · rintro (hc | ⟨u,hu,h⟩)
    · exact Or.inl (Or.inl hc)
    · rcases Set.mem_insert_iff.mp hu with rfl | hu
      · exact Or.inr h
      · exact Or.inl (Or.inr ⟨u,hu,h⟩)

end QSampVerif.HNTest.NativeLabel
