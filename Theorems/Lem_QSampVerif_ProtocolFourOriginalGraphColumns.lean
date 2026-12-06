import Theorems.Lem_QSampVerif_ProtocolFourOriginalRosterLeafInput
import Theorems.Lem_QSampVerif_NativeFourOriginalSupport

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode PauliBinary
open FourOriginalClearFrontier
open scoped Classical Matrix

noncomputable section

private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Word (n : ℕ) := Fin n → ZMod 2

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- The ideal graph columns and any coherent exceptional columns give
the supported clean frontier for every original Four job. All three
normalization and support conditions use the same authenticated roster. -/
theorem originalRosterInitialClear_of_graphColumns
    (columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → Word (jobs[j].resourceRows v) → ℂ)
    (fault : FourJobs jobs → Fin (4^d) → Bool) :
    let width := originalRosterWidth jobs v
    let job := originalRosterJobIndex jobs
    let leaf (i : FourJobs jobs) := finCongr ((jobs[job i].realCopies_of_four d (originalRosterJobIndex_four i)).symm)
    let pattern (i : FourJobs jobs) := jobs[job i].distillationOrientation v
    (∀ i l, fault i l = false → ∃ c : ℂ,
      columns (job i) (leaf i l) = c • jobs[job i].plainResourceColumn v (R.originalJobSecret (job i)) π) →
    ∃ (V : ∀ i, AddSubgroup (Word (width i))) (s : FourJobs jobs → ℂ)
      (F : FourOriginalRosterClear d width pattern V s 0),
      (∀ i, s i ≠ 0) ∧
      (∀ i, vectorWeight (mixedSingleWalsh (publicFrameSplit (pattern i)) (cssAmplitudes (V i) (s i))) = 1) ∧
      (∀ i (r : Fin 3 → Word (width i)),
        preparationDistillationDecodedChecks jobs[job i] (R.originalJobSecret (job i)) (PreparationTreeKind.reportPerm v π) r ↔
          supportedCSSReport (V i) r) ∧
      (∀ i, (F i).SupportBound (fault i)) ∧
      (∀ i l, (F i).columns l = columns (job i) (leaf i l.val)) ∧
      (∀ i, mixedSingleWalsh (publicFrameSplit (pattern i))
        (jobs[job i].plainResourceColumn v (R.originalJobSecret (job i)) π) = cssAmplitudes (V i) (s i)) ∧
      (∀ i l, (F i).bad l = fault i l.val) := by
  intro width job leaf pattern hClean
  obtain ⟨V,s,hScale,hUnit,hCSS⟩ := R.originalRosterCSS_normalized
  let F : FourOriginalRosterClear d width pattern V s 0 := fun i =>
    { columns := fun l => columns (job i) (leaf i l.val)
      bad := fun l => fault i l.val
      clean := by
        intro l hl
        obtain ⟨c,hColumn⟩ := hClean i l.val hl
        let ideal : Word (jobs[job i].resourceRows v) → ℂ :=
          jobs[job i].plainResourceColumn v (R.originalJobSecret (job i)) π
        let E := publicFrameSplit (pattern i)
        have hWalsh : mixedSingleWalsh E ideal = cssAmplitudes (V i) (s i) := (hCSS i).1
        refine ⟨c,?_⟩
        exact (congrArg (mixedSingleWalsh E) hColumn).trans ((mixedSingleWalsh_smul E c ideal).trans
          ((congrArg (fun u : Word (jobs[job i].resourceRows v) → ℂ => c • u) hWalsh).trans
            (funext fun x => mul_comm c (cssAmplitudes (V i) (s i) x)))) }
  refine ⟨V,s,F,hScale,hUnit,fun i => (hCSS i).2,?_,fun _ _ => rfl,fun i => (hCSS i).1,fun _ _ => rfl⟩
  intro i l hl
  have hZero : fourOriginalRosterProgress d 0 i = 0 := by simp [fourOriginalRosterProgress]
  have hHeight : fourOriginalLeafHeight ((fourTreeNodeOrder d).take (fourOriginalRosterProgress d 0 i)) l.val = 0 := by
    simp only [hZero,List.take_zero,fourOriginalLeafHeight,List.foldl_nil]
  rw [hHeight]
  change 1 ≤ (originalFourIntervalFaults (fault i) l.val.val 0).card
  exact Finset.card_pos.mpr ⟨l.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl,le_rfl,by simp⟩⟩

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
