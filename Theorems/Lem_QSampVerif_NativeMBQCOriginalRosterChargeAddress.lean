import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentSupport
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCoherentCut

set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 9950

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

noncomputable section

private abbrev V (plans : List MBQCCopyPlan) (i : Fin plans.length) (t : ℕ) :=
  MBQCOriginalLiveVertex plans[i].shape.rows plans[i].shape.columns
    ((brickworkEdges plans[i].shape.rows plans[i].shape.columns).take t)
private abbrev W {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

/-- Each initial original physical copy vertex has its fixed equatorial
source frequency. Only the binary charge can migrate through CZ. -/
abbrev MBQCOriginalRosterEquatorProfile (plans : List MBQCCopyPlan) :=
  ∀ i : Fin plans.length, Fin plans[i].shape.rows × Fin plans[i].shape.columns → ZMod 8

/-- Identify all still-live equatorial charges with their initial
original physical source vertices. -/
def MBQCOriginalRosterEquatorMatches {plans : List MBQCCopyPlan} {k : ℕ}
    (f : MBQCOriginalRosterCharacters plans k) (freq : MBQCOriginalRosterEquatorProfile plans) : Prop :=
  ∀ j v, (f j v).1 = freq j v.val

private theorem vertexCast_address {plans : List MBQCCopyPlan} (i : Fin plans.length) {a b : ℕ}
    (h : a = b) (v : V plans i b) :
    (((Equiv.cast (congrArg (V plans i) h)).symm) v).val = v.val := by
  subst b
  rfl

/-- The native focus identifies exactly the same physical frequencies
in the active copy and every separately unchanged idle copy. -/
theorem mbqcOriginalRosterFocusCharacters_freq_iff {plans : List MBQCCopyPlan} {k ref offset : ℕ}
    (i : Fin plans.length) (h : mbqcOriginalCopyProgress plans k i = offset)
    (hRest : ∀ j : {j : Fin plans.length // j ≠ i}, mbqcOriginalCopyProgress plans k j.val = mbqcOriginalCopyProgress plans ref j.val)
    (f : MBQCOriginalRosterCharacters plans k) (freq : MBQCOriginalRosterEquatorProfile plans) :
    let out := mbqcOriginalRosterFocusCharacters plans i h hRest f
    MBQCOriginalRosterEquatorMatches f freq ↔
      (∀ v, (out.1 v).1 = freq i v.val) ∧
        ∀ (j : {j : Fin plans.length // j ≠ i}) v, (out.2 j v).1 = freq j.val v.val := by
  intro out
  let e := Equiv.cast (congrArg (V plans i) h)
  let move (j : {j : Fin plans.length // j ≠ i}) := Equiv.cast (congrArg (V plans j.val) (hRest j))
  obtain ⟨hA,hI⟩ := mbqcOriginalRosterFocusCharacters_apply (plans := plans) (k := k) (ref := ref)
    (offset := offset) i h hRest f
  change out.1 = f i ∘ e.symm at hA
  change ∀ j, out.2 j = f j.val ∘ (move j).symm at hI
  constructor
  · intro hf
    refine ⟨?_,?_⟩
    · intro v
      rw [hA,Function.comp_apply,hf,vertexCast_address i h]
    · intro j v
      rw [hI,Function.comp_apply,hf,vertexCast_address j.val (hRest j)]
  · intro hf j v
    by_cases hj : j = i
    · subst j
      have hv := hf.1 (e v)
      rw [hA,Function.comp_apply,Equiv.symm_apply_apply] at hv
      have ha := vertexCast_address i h (e v)
      rw [show (Equiv.cast (congrArg (V plans i) h)).symm (e v) = v from e.symm_apply_apply v] at ha
      exact hv.trans (congrArg (freq i) ha.symm)
    · let z : {j : Fin plans.length // j ≠ i} := ⟨j,hj⟩
      have hv := hf.2 z (move z v)
      rw [hI,Function.comp_apply,Equiv.symm_apply_apply] at hv
      have ha := vertexCast_address z.val (hRest z) (move z v)
      rw [show (Equiv.cast (congrArg (V plans z.val) (hRest z))).symm (move z v) = v from (move z).symm_apply_apply v] at ha
      exact hv.trans (congrArg (freq j) ha.symm)

/-- Every actual original charged roster update preserves the fixed
physical equatorial source profile. The statement compares the exact
original global copy geometry across both sides of the local cut. -/
theorem mbqcOriginalRosterCutAt_coherent_frequency {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) (raw : Qubits s.outW.length)
    (a : (mbqcOriginalRosterCutAt plans S hk cap mode s).Angle)
    (u : MBQCOriginalRosterCoherentSide n plans S k) (freq : MBQCOriginalRosterEquatorProfile plans)
    (hFreq : MBQCOriginalRosterEquatorMatches u.charge freq)
    (q : W (mbqcOriginalRosterCutAt plans S hk cap mode s) × W (mbqcOriginalRosterCutAt plans S hk cap mode s))
    (d : W (mbqcOriginalRosterCutAt plans S hk cap mode s)) (b : Bool) :
    MBQCOriginalRosterEquatorMatches (mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode s raw a u q d b).charge freq := by
  let i := mbqcOriginalEdgeCopy plans hk
  let r := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
  let R := MBQCOriginalRosterRest plans S k i
  let _ : Fintype R := Fintype.ofFinite _
  let inC := mbqcOriginalRosterEdgeCharactersBefore plans hk
  let outC := mbqcOriginalRosterEdgeCharactersAfter plans hk
  let angles := mbqcOriginalCopyAngles plans[i].shape.rows plans[i].shape.columns r 1 (a,())
  let move := mbqcOriginalCopyCoherentAdvance (u.focus hk) cap s raw (mode i) angles q d b
  let new := mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode s raw a u q d b
  have hBefore := (mbqcOriginalRosterFocusCharacters_freq_iff (plans := plans) (k := k) (ref := k)
    (offset := r) i (mbqcOriginalCopyProgress_current plans hk).1 (fun _ => rfl) u.charge freq).mp hFreq
  have hAfter := (mbqcOriginalRosterFocusCharacters_freq_iff (plans := plans) (k := k+1) (ref := k)
    (offset := r+1) i (mbqcOriginalCopyProgress_current plans hk).2
    (fun j => mbqcOriginalCopyProgress_away plans hk j.val j.property) new.charge freq).mpr
  have hLocal : ∀ v, ((u.focus hk).charge v).1 = freq i v.val := hBefore.1
  have hStep := mbqcOriginalCopyCoherentAdvance_charge_address (S := R) (mbqcOriginalEdgeCopy_at plans hk)
    (u.focus hk) (freq i) hLocal cap s raw (mode i) angles q d b
  apply hAfter
  change (∀ v, ((outC new.charge).1 v).1 = freq i v.val) ∧
    ∀ (j : {j : Fin plans.length // j ≠ i}) v, ((outC new.charge).2 j v).1 = freq j.val v.val
  have hChart : outC new.charge = (move.charge,(inC u.charge).2) := Equiv.apply_symm_apply outC _
  rw [hChart]
  exact ⟨hStep,hBefore.2⟩

/-- The original addressed copy with zero incoming source charge uses
its original plaintext update and no additional odd Fourier branch. -/
theorem mbqcOriginalRosterCutAt_coherent_clear_uncharged {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) (raw : Qubits s.outW.length)
    (a : (mbqcOriginalRosterCutAt plans S hk cap mode s).Angle)
    (u : MBQCOriginalRosterCoherentSide n plans S k)
    (hZero : u.charge (mbqcOriginalEdgeCopy plans hk) = fun _ => (0,0))
    (q : W (mbqcOriginalRosterCutAt plans S hk cap mode s) × W (mbqcOriginalRosterCutAt plans S hk cap mode s))
    (d : W (mbqcOriginalRosterCutAt plans S hk cap mode s)) (b : Bool) :
    (mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode s raw a u q d b).clear =
      if b then 0 else (mbqcOriginalRosterCutAt plans S hk cap mode s).clear u.clear q d := by
  let i := mbqcOriginalEdgeCopy plans hk
  let r := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
  let R := MBQCOriginalRosterRest plans S k i
  let _ : Fintype R := Fintype.ofFinite _
  let F := mbqcOriginalRosterEdgeAfter plans S hk
  let angles := mbqcOriginalCopyAngles plans[i].shape.rows plans[i].shape.columns r 1 (a,())
  have hf := (mbqcOriginalRosterFocusCharacters_apply (plans := plans) (k := k) (ref := k)
    (offset := r) i (mbqcOriginalCopyProgress_current plans hk).1 (fun _ => rfl) u.charge).1
  have hz : (u.focus hk).charge = fun _ => (0,0) := by
    change (mbqcOriginalRosterEdgeCharactersBefore plans hk u.charge).1 = _
    exact hf.trans (congrArg (fun f => f ∘ _) hZero)
  have h := mbqcOriginalCopyCoherentAdvance_clear_uncharged (S := R) (mbqcOriginalEdgeCopy_at plans hk)
    (u.focus hk) hz cap s raw (mode i) angles q d b
  change ((mbqcOriginalCopyCoherentAdvance (u.focus hk) cap s raw (mode i) angles q d b).clear ∘ F) = _
  rw [h]
  cases b <;> rfl

end

end QSampVerif
