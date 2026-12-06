import Theorems.Lem_QSampVerif_NativeMBQCOriginalRecordedTerminalModel
import Theorems.Lem_QSampVerif_NativeMBQCOriginalStrictRecordEquiv
import Theorems.Lem_QSampVerif_NativeMBQCOriginalGraphCipherFrame

set_option autoImplicit false
set_option maxHeartbeats 9400000
set_option maxRecDepth 13700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev I (plans : List MBQCCopyPlan) := Fin plans.length
private abbrev Rows (plans : List MBQCCopyPlan) := Σ i : I plans, Fin plans[i].shape.rows
private abbrev W {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

/-- The actual original graph has a single terminal clear product on
its independent copied records. The original shared binary pad and
the selected terminal reader can act on this product without exposing
any private decoded record to the prover. -/
theorem mbqcOriginalRosterTerminalRecordedProduct {n k h : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ)
    (mode : I plans → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (pauli : ∀ j, W (mbqcOriginalRosterCuts plans S cap mode step j) × W (mbqcOriginalRosterCuts plans S cap mode step j))
    (bit : ℕ → Bool) (hTime : k+h ≤ mbqcPlanEdgeRounds plans)
    (hEnd : mbqcPlanEdgeRounds plans ≤ physicalReadPathEnd k h)
    (hCols : ∀ i : I plans, 0 < plans[i].shape.columns)
    (w : MBQCOriginalRosterCoherentSide n plans S k) (v : ∀ i, MBQCOriginalCopyFactor plans k i) (η : S → ℂ)
    (hClear : w.clear = mbqcOriginalRosterClearProduct (fun i => (v i).clear) η)
    (hCharge : w.charge = fun i => (v i).charge) :
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let accept j := (D j).accept
    let owner := mbqcOriginalGraphRecordOwner plans
    let valid (j : ℕ) (_ : k ≤ j) (hj : j < k+h) : ∃ i, owner j = some i :=
      ⟨mbqcOriginalEdgeCopy plans (hj.trans_le hTime),mbqcOriginalGraphRecordOwner_of_lt plans (hj.trans_le hTime)⟩
    let E := mbqcOriginalRosterTerminalFlatEquiv plans S hEnd hCols
    let F := mbqcOriginalRosterTerminalFlatCharacters plans hEnd hCols
    let q := MBQCOriginalCopyChoices.padTape pauli k h
    let b := MBQCOriginalCopyChoices.ofFunction bit k h
    let advance := mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle
    ∀ (d : MBQCOriginalDecodedWords m k h),
    let out := mbqcOriginalDecodedWordsRun m advance k h q d b w
    let split := mbqcOriginalAddressedRecords owner m k h valid d
    (if mbqcOriginalDecodedWordsPass m accept k h d then
      mbqcOriginalTerminalCharacterGauge (F out.charge) *ᵥ (out.clear ∘ E.symm) else 0) =
      fun p => (∏ i, mbqcOriginalRosterRecordedTerminalFactor plans cap mode step raw angle pauli bit hEnd i (hCols i) (v i)
        (split i,fun a => p.1 ⟨i,a⟩)) * η p.2 := by
  intro D m accept owner valid E F q b advance d out split
  let next := mbqcOriginalRecordedFactorAdvance plans cap mode step raw angle pauli bit
  let u i := mbqcOriginalAddressedRecordRun owner m next i k h (split i) (v i)
  have hMask := mbqcOriginalAddressedRecords_pass owner m accept k h valid d
  by_cases hPass : mbqcOriginalDecodedWordsPass m accept k h d
  · have hLocal i : mbqcOriginalAddressedRecordPass owner m accept i k h (split i) := hMask.mpr hPass i
    have hFactors := mbqcOriginalRosterDecodedWords_recordedFactors plans cap mode step raw angle pauli bit k h hTime
      w v η hClear hCharge d
    change out.clear = mbqcOriginalRosterClearProduct (fun i => (u i).clear) η ∧ out.charge = fun i => (u i).charge at hFactors
    rw [if_pos hPass]
    have hProduct := mbqcOriginalRosterTerminalCoherentProduct plans hEnd hCols out u η hFactors.1 hFactors.2
    rw [hProduct]
    funext p
    congr 1
    refine Finset.prod_congr rfl (fun i _ => ?_)
    unfold mbqcOriginalRosterRecordedTerminalFactor decodedCopyVector
    exact (if_pos (decide_eq_true (hLocal i))).symm
  · rw [if_neg hPass]
    obtain ⟨i,hi⟩ := not_forall.mp (fun h => hPass (hMask.mp h))
    funext p
    let factor i := mbqcOriginalRosterRecordedTerminalFactor plans cap mode step raw angle pauli bit hEnd i (hCols i) (v i)
      (split i,fun a => p.1 ⟨i,a⟩)
    have hZero : factor i = 0 := by
      unfold factor mbqcOriginalRosterRecordedTerminalFactor decodedCopyVector
      exact if_neg (fun h => hi (of_decide_eq_true h))
    change 0 = (∏ i, factor i) * η p.2
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hZero,zero_mul]

end

end QSampVerif
