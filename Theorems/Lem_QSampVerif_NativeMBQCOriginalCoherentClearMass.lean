import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterChargeAddress
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCharacterMass
import Theorems.Lem_QSampVerif_NativeMBQCFramedHistories

set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 9950

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev W (rows cols k : ℕ) := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)

/-- At the exact original copy cut, a fixed public Pauli and fixed
Fourier part have total accepted clear weight at most the incoming
weight on the complete addressed copy and all joint spectators. -/
theorem mbqcOriginalCopyCoherentAdvance_clear_mass_le {n rows cols k : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (hk : k < (brickworkEdges rows cols).length)
    (u : MBQCOriginalCopyCoherentSide n rows cols S k)
    (cap : ℕ) (s : RoundStep n) (raw : Qubits s.outW.length)
    (mode : ℕ → ℕ → MBQCHorizontalMode) (angles : ∀ j, mbqcOriginalCopyPublicAngle rows cols j)
    (q : W rows cols k × W rows cols k) (b : Bool) :
    (∑ d ∈ mbqcOriginalCopyAccept rows cols mode k,
      bornWeight (mbqcOriginalCopyCoherentAdvance u cap s raw mode angles q d b).clear) ≤ bornWeight u.clear := by
  have he := List.getElem?_eq_getElem hk
  cases ht : (brickworkEdges rows cols)[k] with
  | horizontal r c =>
    have h := he.trans (congrArg some ht)
    let E := mbqcOriginalHorizontalInputChart h S
    let F := mbqcOriginalHorizontalOutputChart h S
    let R := MBQCOriginalHorizontalRest h S
    let _ : Fintype R := Fintype.ofFinite _
    let word := mbqcOriginalCopyHorizontalWord h
    let left := u.charge (mbqcOriginalHorizontalLeft h)
    let right := u.charge (mbqcOriginalHorizontalSurvivors h (mbqcOriginalHorizontalRight h)).val
    let clear := mbqcOriginalHorizontalCharacterClear (mode r c) (u.clear ∘ E.symm) left right b (word q.1,word q.2)
    have hMass (d : W rows cols k) :
        bornWeight (mbqcOriginalCopyCoherentAdvance u cap s raw mode angles q d b).clear = bornWeight (clear (word d)) := by
      rw [mbqcOriginalCopyCoherentAdvance_horizontal h]
      exact mbqcBornWeight_reindex F _
    rw [mbqcOriginalCopyAccept_horizontal h,Finset.sum_filter]
    simp_rw [hMass]
    let g (d : NativeMeasuredWord 1) := if nativeMBQCOriginalHorizontalPass (mode r c) d then bornWeight (clear d) else 0
    change (∑ d : W rows cols k, g (word d)) ≤ _
    rw [Equiv.sum_comp word g,← Finset.sum_filter]
    have hBound := mbqcOriginalHorizontalCharacterClear_mass_le (mode r c) (u.clear ∘ E.symm) left right b (word q.1,word q.2)
    rw [mbqcBornWeight_reindex E.symm] at hBound
    exact hBound
  | vertical r c =>
    have h := he.trans (congrArg some ht)
    simp only [mbqcOriginalCopyCoherentAdvance_vertical h]
    cases b
    · simpa only [MBQCOriginalCopyCoherentSide.vertical,Bool.false_eq_true,if_false,mbqcOriginalCopyPlainAdvance_vertical h]
        using mbqcOriginalCopyPlainAdvance_mass_le hk mode u.clear q
    · simp only [MBQCOriginalCopyCoherentSide.vertical,if_true,bornWeight,Pi.zero_apply,norm_zero,zero_pow (by decide : 2 ≠ 0),
        Finset.sum_const_zero]
      exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private abbrev DW {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

/-- The same accepted clear bound holds on the exact original roster
chart, with the actual full raw reply retained in the chosen cut. -/
theorem mbqcOriginalRosterCutAt_coherent_clear_mass_le {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) (raw : Qubits s.outW.length)
    (a : (mbqcOriginalRosterCutAt plans S hk cap mode s).Angle)
    (u : MBQCOriginalRosterCoherentSide n plans S k) :
    let D := mbqcOriginalRosterCutAt plans S hk cap mode s
    ∀ (q : DW D × DW D) (b : Bool),
      (∑ d ∈ D.accept, bornWeight (mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode s raw a u q d b).clear) ≤
        bornWeight u.clear := by
  intro D q b
  let i := mbqcOriginalEdgeCopy plans hk
  let r := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
  let E := mbqcOriginalRosterEdgeBefore plans S hk
  let F := mbqcOriginalRosterEdgeAfter plans S hk
  let R := MBQCOriginalRosterRest plans S k i
  let _ : Fintype R := Fintype.ofFinite _
  let angles := mbqcOriginalCopyAngles plans[i].shape.rows plans[i].shape.columns r 1 (a,())
  let advance d := mbqcOriginalCopyCoherentAdvance (u.focus hk) cap s raw (mode i) angles q d b
  have h (d : DW D) : bornWeight (mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode s raw a u q d b).clear =
      bornWeight (advance d).clear := mbqcBornWeight_reindex F _
  simp only [h]
  have hBound := mbqcOriginalCopyCoherentAdvance_clear_mass_le (S := R) (mbqcOriginalEdgeCopy_at plans hk)
    (u.focus hk) cap s raw (mode i) angles q b
  change _ ≤ bornWeight (u.clear ∘ E.symm) at hBound
  rw [mbqcBornWeight_reindex E.symm] at hBound
  exact hBound

end

end QSampVerif
