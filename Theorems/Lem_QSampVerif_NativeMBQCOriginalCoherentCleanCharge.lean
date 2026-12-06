import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterChargeAddress

set_option autoImplicit false
set_option maxHeartbeats 7100000
set_option maxRecDepth 10500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

noncomputable section

private abbrev V (plans : List MBQCCopyPlan) (i : Fin plans.length) (t : ℕ) :=
  MBQCOriginalLiveVertex plans[i].shape.rows plans[i].shape.columns
    ((brickworkEdges plans[i].shape.rows plans[i].shape.columns).take t)

private abbrev W {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

private theorem zero_comp_equiv {A B C : Type*} [Zero C] (e : A ≃ B) (f : B → C) :
    f ∘ e = 0 ↔ f = 0 := by
  constructor
  · intro h
    funext b
    simpa only [Function.comp_apply,Equiv.apply_symm_apply,Pi.zero_apply] using congrFun h (e.symm b)
  · rintro rfl
    rfl

/-- On its original focus chart, a copy has zero charge precisely
when its complete charge table on the original roster is zero. -/
theorem mbqcOriginalRosterFocusCharacters_zero_iff {plans : List MBQCCopyPlan} {k ref offset : ℕ}
    (i : Fin plans.length) (h : mbqcOriginalCopyProgress plans k i = offset)
    (hRest : ∀ j : {j : Fin plans.length // j ≠ i}, mbqcOriginalCopyProgress plans k j.val = mbqcOriginalCopyProgress plans ref j.val)
    (f : MBQCOriginalRosterCharacters plans k) :
    let out := mbqcOriginalRosterFocusCharacters plans i h hRest f
    (out.1 = 0 ↔ f i = 0) ∧ ∀ j : {j : Fin plans.length // j ≠ i}, out.2 j = 0 ↔ f j.val = 0 := by
  intro out
  let e := Equiv.cast (congrArg (V plans i) h)
  let move (j : {j : Fin plans.length // j ≠ i}) := Equiv.cast (congrArg (V plans j.val) (hRest j))
  obtain ⟨hA,hI⟩ := mbqcOriginalRosterFocusCharacters_apply (plans := plans) (k := k) (ref := ref)
    (offset := offset) i h hRest f
  change out.1 = f i ∘ e.symm at hA
  change ∀ j, out.2 j = f j.val ∘ (move j).symm at hI
  refine ⟨?_,?_⟩
  · rw [hA]
    exact zero_comp_equiv e.symm _
  · intro j
    rw [hI]
    exact zero_comp_equiv (move j).symm _

/-- Original source frequencies cannot spread to a different raw
copy. A zero charge on a designated original copy stays zero through
that copy's updates and every other copy's physical cut. -/
theorem mbqcOriginalRosterCutAt_coherentCharge_zero {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) (raw : Qubits s.outW.length)
    (a : (mbqcOriginalRosterCutAt plans S hk cap mode s).Angle)
    (u : MBQCOriginalRosterCoherentSide n plans S k) (target : Fin plans.length) (hTarget : u.charge target = 0)
    (q : W (mbqcOriginalRosterCutAt plans S hk cap mode s) × W (mbqcOriginalRosterCutAt plans S hk cap mode s))
    (d : W (mbqcOriginalRosterCutAt plans S hk cap mode s)) (b : Bool) :
    (mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode s raw a u q d b).charge target = 0 := by
  let i := mbqcOriginalEdgeCopy plans hk
  let r := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
  let R := MBQCOriginalRosterRest plans S k i
  let _ : Fintype R := Fintype.ofFinite _
  let inC := mbqcOriginalRosterEdgeCharactersBefore plans hk
  let outC := mbqcOriginalRosterEdgeCharactersAfter plans hk
  let angles := mbqcOriginalCopyAngles plans[i].shape.rows plans[i].shape.columns r 1 (a,())
  let move := mbqcOriginalCopyCoherentAdvance (u.focus hk) cap s raw (mode i) angles q d b
  let new := mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode s raw a u q d b
  have hBefore := mbqcOriginalRosterFocusCharacters_zero_iff (plans := plans) (k := k) (ref := k)
    (offset := r) i (mbqcOriginalCopyProgress_current plans hk).1 (fun _ => rfl) u.charge
  have hAfter := mbqcOriginalRosterFocusCharacters_zero_iff (plans := plans) (k := k+1) (ref := k)
    (offset := r+1) i (mbqcOriginalCopyProgress_current plans hk).2
    (fun j => mbqcOriginalCopyProgress_away plans hk j.val j.property) new.charge
  change (((inC u.charge).1 = 0 ↔ u.charge i = 0) ∧
    ∀ j : {j : Fin plans.length // j ≠ i}, (inC u.charge).2 j = 0 ↔ u.charge j.val = 0) at hBefore
  change (((outC new.charge).1 = 0 ↔ new.charge i = 0) ∧
    ∀ j : {j : Fin plans.length // j ≠ i}, (outC new.charge).2 j = 0 ↔ new.charge j.val = 0) at hAfter
  have hChart : outC new.charge = (move.charge,(inC u.charge).2) := Equiv.apply_symm_apply outC _
  rw [hChart] at hAfter
  change new.charge target = 0
  by_cases hh : target = i
  · subst target
    apply hAfter.1.mp
    exact mbqcOriginalCopyCoherentAdvance_charge_zero (u.focus hk) (hBefore.1.mpr hTarget)
      cap s raw (mode i) angles q d b
  · let j : {j : Fin plans.length // j ≠ i} := ⟨target,hh⟩
    exact (hAfter.2 j).mp ((hBefore.2 j).mpr hTarget)

end

end QSampVerif
