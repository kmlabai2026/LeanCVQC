import Theorems.Lem_QSampVerif_ProtocolFourOriginalRosterReplayKeys
import Theorems.Lem_QSampVerif_ProtocolFourOriginalKeptRoots

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 9800
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode PauliBinary
open FourOriginalClearFrontier
open scoped Classical Matrix

noncomputable section

private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev RosterLeaves (jobs : List PreparationTreeKind) (d : ℕ) :=
  Σ j : Fin jobs.length, Fin (jobs[j].realCopies d)

private def fourLeafIndex {jobs : List PreparationTreeKind} (d : ℕ) (i : FourJobs jobs) :
    Fin (4^d) ≃ Fin (jobs[originalRosterJobIndex jobs i].realCopies d) :=
  finCongr ((jobs[originalRosterJobIndex jobs i].realCopies_of_four d (originalRosterJobIndex_four i)).symm)

private def fourRosterInitialLive {jobs : List PreparationTreeKind} (d : ℕ) (i : FourJobs jobs) :
    FourOriginalLiveLeaf ((fourTreeNodeOrder d).take (fourOriginalRosterProgress d 0 i)) ≃ Fin (4^d) :=
  { toFun := Subtype.val
    invFun := fun l => ⟨l,by
      have h : fourOriginalRosterProgress d 0 i = 0 := by simp [fourOriginalRosterProgress]
      rw [h,List.take_zero]
      exact fun _ h => by cases h⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private def fourRosterLeafEquiv (jobs : List PreparationTreeKind) (d : ℕ) :
    (Σ _ : FourJobs jobs, Fin (4^d)) ≃ {a : RosterLeaves jobs d // jobs[a.1] ≠ .ccz} :=
  Equiv.ofBijective (fun a => ⟨⟨originalRosterJobIndex jobs a.1,fourLeafIndex d a.1 a.2⟩,
    originalRosterJobIndex_four a.1⟩) (by
    constructor
    · rintro ⟨i,l⟩ ⟨j,m⟩ h
      have he : originalRosterJobIndex jobs i = originalRosterJobIndex jobs j :=
        congrArg (fun a : {a : RosterLeaves jobs d // jobs[a.1] ≠ .ccz} => a.val.1) h
      have hij : i = j := (originalRosterJobEquiv jobs).injective (Subtype.ext he)
      subst j
      exact congrArg (Sigma.mk i) (Fin.ext (congrArg
        (fun a : {a : RosterLeaves jobs d // jobs[a.1] ≠ .ccz} => a.val.2.val) h))
    · rintro ⟨⟨j,l⟩,hKind⟩
      obtain ⟨i,hi⟩ := (originalRosterJobEquiv jobs).surjective ⟨j,hKind⟩
      have hj : originalRosterJobIndex jobs i = j := congrArg Subtype.val hi
      subst j
      refine ⟨⟨i,(fourLeafIndex d i).symm l⟩,Subtype.ext ?_⟩
      exact congrArg (Sigma.mk (originalRosterJobIndex jobs i)) ((fourLeafIndex d i).apply_symm_apply l))

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- The original strict check and its honest column share one normalized
CSS description at every selected mixed-width Four job. -/
theorem originalRosterCSS_normalized :
    let width := originalRosterWidth jobs v
    let pattern (i : FourJobs jobs) := jobs[originalRosterJobIndex jobs i].distillationOrientation v
    ∃ (V : ∀ i, AddSubgroup (Word (width i))) (s : FourJobs jobs → ℂ),
      (∀ i, s i ≠ 0) ∧
      (∀ i, vectorWeight (mixedSingleWalsh (publicFrameSplit (pattern i)) (cssAmplitudes (V i) (s i))) = 1) ∧
      ∀ i, let j := originalRosterJobIndex jobs i
        mixedSingleWalsh (publicFrameSplit (pattern i))
          (jobs[j].plainResourceColumn v (R.originalJobSecret j) π) = cssAmplitudes (V i) (s i) ∧
        ∀ r : Fin 3 → Word (width i),
          preparationDistillationDecodedChecks jobs[j] (R.originalJobSecret j) (PreparationTreeKind.reportPerm v π) r ↔
            supportedCSSReport (V i) r := by
  intro width pattern
  obtain ⟨V,s,hFrame⟩ := R.originalRosterCSS_exists
  have hUnit (i : FourJobs jobs) :
      vectorWeight (mixedSingleWalsh (publicFrameSplit (pattern i)) (cssAmplitudes (V i) (s i))) = 1 := by
    let W : (Word (width i) → ℂ) → Word (width i) → ℂ := mixedSingleWalsh (publicFrameSplit (pattern i))
    let u := jobs[originalRosterJobIndex jobs i].plainResourceColumn v (R.originalJobSecret (originalRosterJobIndex jobs i)) π
    have he : W (W u) = W (cssAmplitudes (V i) (s i)) := congrArg W (hFrame i).1
    have hu : W (cssAmplitudes (V i) (s i)) = u := he.symm.trans (mixedSingleWalsh_involutive _ u)
    exact (congrArg (fun u : Word (width i) → ℂ => vectorWeight u) hu).trans
      ((jobs[originalRosterJobIndex jobs i]).plainResourceColumn_weight v (R.originalJobSecret (originalRosterJobIndex jobs i)) π)
  refine ⟨V,s,?_,hUnit,hFrame⟩
  intro i hi
  have hZero : cssAmplitudes (V i) (s i) = 0 := by funext z; simp [cssAmplitudes,hi]
  have h := (mixedSingleWalsh_weight (publicFrameSplit (pattern i)) (cssAmplitudes (V i) (s i))).symm.trans (hUnit i)
  have hh := (congrArg (fun u : Word (width i) → ℂ => vectorWeight u) hZero).symm.trans h
  simp only [vectorWeight,Pi.zero_apply,norm_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,zero_ne_one] at hh

/-- The entering Four words occupy their actual selected physical
prepared-copy wires. CCZ leaves remain in the outside reference. -/
def originalRosterLeafPlace :
    (Σ j : FourJobs jobs, Fin (4^d) × Fin (originalRosterWidth jobs v j)) ↪ Fin ambient where
  toFun a := R.originalWirePlacement
    ⟨originalRosterJobIndex jobs a.1,fourLeafIndex d a.1 a.2.1,a.2.2⟩
  inj' := by
    rintro ⟨i,l,u⟩ ⟨j,m,w⟩ h
    have he := R.originalWirePlacement.injective h
    have hij : i = j := (originalRosterJobEquiv jobs).injective (Subtype.ext (congrArg Sigma.fst he))
    subst j
    have hl : l = m := Fin.ext (congrArg (fun a => a.2.1.val) he)
    have hw : u = w := Fin.ext (congrArg (fun a => a.2.2.val) he)
    exact congrArg (Sigma.mk i) (Prod.ext hl hw)

theorem originalRosterLeafPlace_range :
    Set.range R.originalRosterLeafPlace = forestSelectedWires R.originalWirePlacement (fun a => jobs[a.1] ≠ .ccz) := by
  ext x
  constructor
  · rintro ⟨⟨i,l,u⟩,rfl⟩
    exact ⟨⟨originalRosterJobIndex jobs i,fourLeafIndex d i l,u⟩,originalRosterJobIndex_four i,rfl⟩
  · rintro ⟨⟨j,l,u⟩,hKind,rfl⟩
    obtain ⟨i,hi⟩ := (originalRosterJobEquiv jobs).surjective ⟨j,hKind⟩
    have hj : originalRosterJobIndex jobs i = j := congrArg Subtype.val hi
    subst j
    exact ⟨⟨i,(fourLeafIndex d i).symm l,u⟩,congrArg (fun l => R.originalWirePlacement
      ⟨originalRosterJobIndex jobs i,l,u⟩) ((fourLeafIndex d i).apply_symm_apply l)⟩

private def fourRosterLeafWords (jobs : List PreparationTreeKind) (v d : ℕ) :
    ((Σ j : FourJobs jobs, Fin (4^d) × Fin (originalRosterWidth jobs v j)) → Bool) ≃
      FourOriginalRosterWords d (originalRosterWidth jobs v) 0 where
  toFun b j l := (bitsEquiv _).symm (fun w => b ⟨j,l.val,w⟩)
  invFun z a := bitsEquiv _ (z a.1 ((fourRosterInitialLive d a.1).symm a.2.1)) a.2.2
  left_inv b := by
    funext ⟨j,l,u⟩
    change bitsEquiv _ ((bitsEquiv _).symm (fun w => b ⟨j,l,w⟩)) u = _
    exact congrFun ((bitsEquiv (originalRosterWidth jobs v j)).apply_symm_apply _) u
  right_inv z := by
    funext j l
    have h : (fourRosterInitialLive d j).symm l.val = l := (fourRosterInitialLive d j).symm_apply_apply l
    change (bitsEquiv _).symm (bitsEquiv _ (z j ((fourRosterInitialLive d j).symm l.val))) = _
    rw [Equiv.symm_apply_apply]
    exact congrArg (z j) h

/-- The exact entering mixed-width Four chart and the complete
unopened complement in the original preparation prover register. -/
def originalRosterLeafPhysicalBasis :
    Qubits ambient ≃ FourOriginalRosterWords d (originalRosterWidth jobs v) 0 ×
      ({w : Fin ambient // w ∉ Set.range R.originalRosterLeafPlace} → Bool) :=
  (targetLoadedBasis R.originalRosterLeafPlace).trans
    ((fourRosterLeafWords jobs v d).prodCongr (Equiv.refl _))

/-- The padded original Four input product equals the selected graph
columns on their actual physical basis, with an arbitrary carried ket. -/
theorem originalRosterLeafInput_onPhysicalBasis
    (V : ∀ i : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v i))) (s : FourJobs jobs → ℂ)
    (columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → Word (jobs[j].resourceRows v) → ℂ)
    (x : Qubits ambient) {S : Type*} (aux : S → ℂ) (a : S) :
    let width := originalRosterWidth jobs v
    let pattern (j : FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    ∀ (F : FourOriginalRosterClear d width pattern V s 0)
      (_hColumns : ∀ i l, (F i).columns l = columns (originalRosterJobIndex jobs i) (fourLeafIndex d i l.val))
      (pad : ∀ i, Fin (4^d) → Key (width i)),
    F.padded (fun i l => pad i l.val) aux ((R.originalRosterLeafPhysicalBasis x).1,a) =
      (∏ i : FourJobs jobs, ∏ l : Fin (4^d),
        (wordPadMatrix (pad i l) *ᵥ columns (originalRosterJobIndex jobs i) (fourLeafIndex d i l))
          ((bitsEquiv _).symm (fun w => x (R.originalRosterLeafPlace ⟨i,l,w⟩)))) * aux a := by
  intro width pattern F hColumns pad
  unfold FourOriginalRosterClear.padded
  apply congrArg (· * aux a)
  apply Finset.prod_congr rfl
  intro i _
  let E := fourRosterInitialLive d i
  unfold FourOriginalClearFrontier.padded
  simp only [mul_one]
  rw [← E.symm.prod_comp]
  apply Finset.prod_congr rfl
  intro l _
  rw [hColumns]
  rfl

/-- The actual selected graph product on the entering Four wires uses
the same factorization as the analytic original leaf chart. -/
theorem originalRosterLeafInput_eq_selectedProduct
    (V : ∀ i : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v i))) (s : FourJobs jobs → ℂ)
    (columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → Word (jobs[j].resourceRows v) → ℂ)
    (x : Qubits ambient) {S : Type*} (aux : S → ℂ) (a : S) :
    let width := originalRosterWidth jobs v
    let pattern (j : FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    ∀ (F : FourOriginalRosterClear d width pattern V s 0),
      (∀ i l, wordPadMatrix (R.originalRosterLeafPads i l.val) *ᵥ (F i).columns l =
        columns (originalRosterJobIndex jobs i) (fourLeafIndex d i l.val)) →
      F.padded (fun i l => R.originalRosterLeafPads i l.val) aux ((R.originalRosterLeafPhysicalBasis x).1,a) =
        forestSelectedProduct R.originalWirePlacement (fun u => jobs[u.1] ≠ .ccz) columns x * aux a := by
  intro width pattern F hColumns
  unfold FourOriginalRosterClear.padded
  apply congrArg (· * aux a)
  let e := fourRosterLeafEquiv jobs d
  let value (u : {u : RosterLeaves jobs d // jobs[u.1] ≠ .ccz}) :=
    forestColumn R.originalWirePlacement columns u.val x
  have hProduct (i : FourJobs jobs) :
      (F i).padded (fun l => R.originalRosterLeafPads i l.val) (fun _ : Unit => 1)
        ((R.originalRosterLeafPhysicalBasis x).1 i,()) = ∏ l : Fin (4^d), value (e ⟨i,l⟩) := by
    unfold FourOriginalClearFrontier.padded
    simp only [mul_one]
    rw [← (fourRosterInitialLive d i).symm.prod_comp]
    apply Finset.prod_congr rfl
    intro l _
    rw [hColumns]
    rfl
  change (∏ i, (F i).padded (fun l => R.originalRosterLeafPads i l.val) (fun _ : Unit => 1)
    ((R.originalRosterLeafPhysicalBasis x).1 i,())) = _
  simp only [hProduct]
  rw [← Fintype.prod_sigma (fun t => value (e t)),e.prod_comp value]
  exact (Finset.prod_subtype _ (by simp) (fun u : RosterLeaves jobs d =>
    forestColumn R.originalWirePlacement columns u x)).symm

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
