import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalCopyFactors

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev I (plans : List MBQCCopyPlan) := Fin plans.length
private abbrev R (plans : List MBQCCopyPlan) (i : I plans) := Fin plans[i].shape.rows
private abbrev W {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

/-- The charged clear factor of one original copy on its true
terminal rows, with its whole private decoded word retained in a
common basis. Rejected native records have zero amplitude. -/
def mbqcOriginalRosterRecordedTerminalFactor {n k h : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ)
    (mode : I plans → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (pauli : ∀ j, W (mbqcOriginalRosterCuts plans S cap mode step j) × W (mbqcOriginalRosterCuts plans S cap mode step j))
    (b : ℕ → Bool) (hEnd : mbqcPlanEdgeRounds plans ≤ physicalReadPathEnd k h)
    (i : I plans) (hCols : 0 < plans[i].shape.columns) (v : MBQCOriginalCopyFactor plans k i) :
    let m j := (mbqcOriginalRosterCuts plans S cap mode step j).width
    let owner := mbqcOriginalGraphRecordOwner plans
    (MBQCOriginalCopyChoices (fun j => MBQCOriginalAddressedWord owner m j i) k h × (R plans i → Bool)) → ℂ :=
  let D := mbqcOriginalRosterCuts plans S cap mode step
  let m j := (D j).width
  let owner := mbqcOriginalGraphRecordOwner plans
  let next := mbqcOriginalRecordedFactorAdvance plans cap mode step raw angle pauli b
  decodedCopyVector (fun d => decide (mbqcOriginalAddressedRecordPass owner m (fun j => (D j).accept) i k h d))
    (fun d => mbqcOriginalRosterTerminalCopyFactor plans hEnd i hCols
      (mbqcOriginalAddressedRecordRun owner m next i k h d v))

/-- The actual local factor has norm at most its incoming norm, with
its original admitted decoded record retained and its clear
terminal gauge and coordinate transition included. -/
theorem mbqcOriginalRosterRecordedTerminalFactor_mass_le {n k h : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ)
    (mode : I plans → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (pauli : ∀ j, W (mbqcOriginalRosterCuts plans S cap mode step j) × W (mbqcOriginalRosterCuts plans S cap mode step j))
    (b : ℕ → Bool) (hTime : k+h ≤ mbqcPlanEdgeRounds plans)
    (hEnd : mbqcPlanEdgeRounds plans ≤ physicalReadPathEnd k h)
    (i : I plans) (hCols : 0 < plans[i].shape.columns) (v : MBQCOriginalCopyFactor plans k i) :
    bornWeight (mbqcOriginalRosterRecordedTerminalFactor plans cap mode step raw angle pauli b hEnd i hCols v) ≤
      bornWeight v.clear := by
  unfold mbqcOriginalRosterRecordedTerminalFactor
  dsimp only
  rw [bornWeight_decodedCopyVector]
  simp only [mbqcOriginalRosterTerminalCopyFactor_mass]
  have h := mbqcOriginalRosterRecordedCopy_mass_le plans cap mode step raw angle pauli b k h hTime i v
  simpa only [bornWeight_decodedCopyVector] using h

/-- The two Fourier arms have equal recorded terminal factors on the
same actual clear inputs and supported choices outside the union of
their damaged original source copies. -/
theorem mbqcOriginalRosterRecordedTerminalFactor_agrees {n k h : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ)
    (mode : I plans → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (pauli : ∀ j, W (mbqcOriginalRosterCuts plans S cap mode step j) × W (mbqcOriginalRosterCuts plans S cap mode step j))
    (b b' : ℕ → Bool) (hTime : k+h ≤ mbqcPlanEdgeRounds plans)
    (hEnd : mbqcPlanEdgeRounds plans ≤ physicalReadPathEnd k h)
    (hCols : ∀ i : I plans, 0 < plans[i].shape.columns)
    (damagedLeft damagedRight : Finset (I plans))
    (left right : ∀ i, MBQCOriginalCopyFactor plans k i)
    (hInit : ∀ i ∉ damagedLeft ∪ damagedRight, left i = right i)
    (hBit : ∀ i ∉ damagedLeft ∪ damagedRight, ∀ j, k ≤ j → j < k+h →
      mbqcOriginalGraphRecordOwner plans j = some i → b j = b' j) :
    ∀ i ∉ damagedLeft ∪ damagedRight,
      mbqcOriginalRosterRecordedTerminalFactor plans cap mode step raw angle pauli b hEnd i (hCols i) (left i) =
        mbqcOriginalRosterRecordedTerminalFactor plans cap mode step raw angle pauli b' hEnd i (hCols i) (right i) := by
  intro i hi
  have h := mbqcOriginalRosterRecordedTerminalCopy_agrees plans cap mode step raw angle pauli b b' hTime hEnd hCols
    damagedLeft damagedRight left right hInit hBit i hi
  unfold mbqcOriginalRosterRecordedTerminalFactor
  dsimp only
  apply congrArg (decodedCopyVector _)
  exact funext h

/-- Odd parts on an initially uncharged copy annihilate its entire
original recorded terminal factor. This holds on the whole private
record, including original rejected rows. -/
theorem mbqcOriginalRosterRecordedTerminalFactor_clean_odd {n k h : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ)
    (mode : I plans → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (pauli : ∀ j, W (mbqcOriginalRosterCuts plans S cap mode step j) × W (mbqcOriginalRosterCuts plans S cap mode step j))
    (bit : ℕ → Bool) (hTime : k+h ≤ mbqcPlanEdgeRounds plans)
    (hEnd : mbqcPlanEdgeRounds plans ≤ physicalReadPathEnd k h)
    (i : I plans) (hCols : 0 < plans[i].shape.columns) (v : MBQCOriginalCopyFactor plans k i) (hv : v.charge = 0)
    (hOdd : ∃ j, k ≤ j ∧ j < k+h ∧ mbqcOriginalGraphRecordOwner plans j = some i ∧ bit j = true) :
    mbqcOriginalRosterRecordedTerminalFactor plans cap mode step raw angle pauli bit hEnd i hCols v = 0 := by
  let D := mbqcOriginalRosterCuts plans S cap mode step
  let m j := (D j).width
  let owner := mbqcOriginalGraphRecordOwner plans
  let next := mbqcOriginalRecordedFactorAdvance plans cap mode step raw angle pauli bit
  funext ⟨d,p⟩
  let accepted := mbqcOriginalAddressedRecordPass owner m (fun j => (D j).accept) i k h d
  let out := mbqcOriginalAddressedRecordRun owner m next i k h d v
  change (if decide accepted then mbqcOriginalRosterTerminalCopyFactor plans hEnd i hCols out p else 0) = 0
  by_cases hPass : accepted
  · have hClean := mbqcOriginalRosterRecordedCopy_clean plans cap mode step raw angle pauli bit i k h hTime v hv d hPass
    have hZero : out.clear = 0 := hClean.2 (Or.inr hOdd)
    rw [if_pos (decide_eq_true hPass)]
    let E := mbqcOriginalRosterTerminalVertex plans hEnd i hCols
    have hCleanWord : (fun p : R plans i → Bool => out.clear (p ∘ E)) = 0 := by
      rw [hZero]
      rfl
    change (mbqcOriginalTerminalCopyGauge (out.charge ∘ E.symm) *ᵥ (fun p => out.clear (p ∘ E))) p = 0
    rw [hCleanWord,Matrix.mulVec_zero]
    rfl
  · exact if_neg (fun hp => hPass (of_decide_eq_true hp))

/-- Source charge confined to the two original damaged sets makes
the recorded copy factors agree outside their union on each
nonzero pair. The only discarded pair choices have a zero local
factor and hence give a zero clear product. -/
theorem mbqcOriginalRosterRecordedTerminalFactor_clean_agrees {n k h : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ)
    (mode : I plans → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (pauli : ∀ j, W (mbqcOriginalRosterCuts plans S cap mode step j) × W (mbqcOriginalRosterCuts plans S cap mode step j))
    (b b' : ℕ → Bool) (hTime : k+h ≤ mbqcPlanEdgeRounds plans)
    (hEnd : mbqcPlanEdgeRounds plans ≤ physicalReadPathEnd k h)
    (hCols : ∀ i : I plans, 0 < plans[i].shape.columns)
    (damagedLeft damagedRight : Finset (I plans)) (left right : ∀ i, MBQCOriginalCopyFactor plans k i)
    (hInitial : ∀ i ∉ damagedLeft ∪ damagedRight, (left i).clear = (right i).clear ∧
      (left i).charge = 0 ∧ (right i).charge = 0) :
    let a i := mbqcOriginalRosterRecordedTerminalFactor plans cap mode step raw angle pauli b hEnd i (hCols i) (left i)
    let c i := mbqcOriginalRosterRecordedTerminalFactor plans cap mode step raw angle pauli b' hEnd i (hCols i) (right i)
    (∀ i, a i ≠ 0) → (∀ i, c i ≠ 0) → ∀ i ∉ damagedLeft ∪ damagedRight, a i = c i := by
  intro a c hA hC
  have hInit (i : I plans) (hi : i ∉ damagedLeft ∪ damagedRight) : left i = right i := by
    obtain ⟨hClear,hLeft,hRight⟩ := hInitial i hi
    cases hL : left i with
    | mk ψ f =>
      cases hR : right i with
      | mk φ g =>
        simp only [hL,hR] at hClear hLeft hRight
        exact congrArg₂ (MBQCOriginalCopyFactor.mk (plans := plans) (k := k) (i := i)) hClear (hLeft.trans hRight.symm)
  have hBit (i : I plans) (hi : i ∉ damagedLeft ∪ damagedRight) (j : ℕ) (hJ : k ≤ j) (hj : j < k+h)
      (hOwner : mbqcOriginalGraphRecordOwner plans j = some i) : b j = b' j := by
    obtain ⟨_,hLeft,hRight⟩ := hInitial i hi
    have hB : b j = false := by
      by_contra hb
      exact hA i (mbqcOriginalRosterRecordedTerminalFactor_clean_odd plans cap mode step raw angle pauli b hTime hEnd
        i (hCols i) (left i) hLeft ⟨j,hJ,hj,hOwner,Bool.eq_true_of_not_eq_false hb⟩)
    have hB' : b' j = false := by
      by_contra hb
      exact hC i (mbqcOriginalRosterRecordedTerminalFactor_clean_odd plans cap mode step raw angle pauli b' hTime hEnd
        i (hCols i) (right i) hRight ⟨j,hJ,hj,hOwner,Bool.eq_true_of_not_eq_false hb⟩)
    exact hB.trans hB'.symm
  exact mbqcOriginalRosterRecordedTerminalFactor_agrees plans cap mode step raw angle pauli b b' hTime hEnd hCols
    damagedLeft damagedRight left right hInit hBit

end

end QSampVerif
