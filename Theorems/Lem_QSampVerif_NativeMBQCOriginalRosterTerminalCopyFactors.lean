import Theorems.Lem_QSampVerif_NativeMBQCOriginalTerminalCopyFactors
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalCoherent
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCleanRecords

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 12700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev I (plans : List MBQCCopyPlan) := Fin plans.length
private abbrev R (plans : List MBQCCopyPlan) (i : I plans) := Fin plans[i].shape.rows
private abbrev Rows (plans : List MBQCCopyPlan) := Σ i : I plans, R plans i

private abbrev Word {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

/-- The local factor at the true original terminal row bank, including
the exact source-character gauge before the independent final row pad. -/
def mbqcOriginalRosterTerminalCopyFactor (plans : List MBQCCopyPlan) {k : ℕ}
    (hk : mbqcPlanEdgeRounds plans ≤ k) (i : I plans) (hCols : 0 < plans[i].shape.columns)
    (v : MBQCOriginalCopyFactor plans k i) : (R plans i → Bool) → ℂ :=
  let E := mbqcOriginalRosterTerminalVertex plans hk i hCols
  mbqcOriginalTerminalCopyGauge (v.charge ∘ E.symm) *ᵥ (fun p => v.clear (p ∘ E))

/-- The terminal gauge and the original row reindexing keep exactly
the old local Born norm, for every copied private graph record. -/
theorem mbqcOriginalRosterTerminalCopyFactor_mass (plans : List MBQCCopyPlan) {k : ℕ}
    (hk : mbqcPlanEdgeRounds plans ≤ k) (i : I plans) (hCols : 0 < plans[i].shape.columns)
    (v : MBQCOriginalCopyFactor plans k i) :
    bornWeight (mbqcOriginalRosterTerminalCopyFactor plans hk i hCols v) = bornWeight v.clear := by
  let E := mbqcOriginalRosterTerminalVertex plans hk i hCols
  have hGauge := mbqcOriginalTerminalCopyGauge_mass (v.charge ∘ E.symm) (fun p => v.clear (p ∘ E))
  exact hGauge.trans (mbqcBornWeight_reindex (Equiv.arrowCongr E.symm (Equiv.refl Bool)) v.clear)

/-- On a pristine copy the terminal gauge vanishes, so the exact
native original plaintext factor is preserved on the actual rows. -/
theorem mbqcOriginalRosterTerminalCopyFactor_clean (plans : List MBQCCopyPlan) {k : ℕ}
    (hk : mbqcPlanEdgeRounds plans ≤ k) (i : I plans) (hCols : 0 < plans[i].shape.columns)
    (v : MBQCOriginalCopyFactor plans k i) (hv : v.charge = 0) :
    mbqcOriginalRosterTerminalCopyFactor plans hk i hCols v =
      fun p => v.clear (p ∘ mbqcOriginalRosterTerminalVertex plans hk i hCols) := by
  let E := mbqcOriginalRosterTerminalVertex plans hk i hCols
  change mbqcOriginalTerminalCopyGauge (v.charge ∘ E.symm) *ᵥ (fun p => v.clear (p ∘ E)) = _
  have hZero : v.charge ∘ E.symm = 0 := by rw [hv]; rfl
  rw [hZero,mbqcOriginalTerminalCopyGauge_zero,Matrix.one_mulVec]

private theorem gaugeProduct_withEnumeration {J S : Type*} [Fintype J] [DecidableEq J]
    [Fintype S] [DecidableEq S] {A : J → Type*} [∀ j, Fintype (A j)]
    (f : (Σ j,A j) → MBQCOriginalKeyCharacter) (u : ∀ j, (A j → Bool) → ℂ) (η : S → ℂ)
    (whole : Fintype (((Σ j,A j) → Bool) × S)) (localWord : ∀ j, Fintype (A j → Bool)) :
    @Matrix.mulVec _ _ _ _ whole (mbqcOriginalTerminalCharacterGauge f)
      (fun p => (∏ i, u i (fun x => p.1 ⟨i,x⟩)) * η p.2) =
      fun p => (∏ i, (@Matrix.mulVec _ _ _ _ (localWord i) (mbqcOriginalTerminalCopyGauge (fun x => f ⟨i,x⟩))
        (u i)) (fun x => p.1 ⟨i,x⟩)) * η p.2 := by
  have hw : whole = (inferInstance : Fintype (((Σ j,A j) → Bool) × S)) := Subsingleton.elim _ _
  have hl : localWord = (fun j => inferInstance : ∀ j, Fintype (A j → Bool)) := by
    funext j
    exact Subsingleton.elim _ _
  rw [hw,hl]
  have he := mbqcOriginalTerminalCharacterGauge_copyProduct (I := A) f u η
  dsimp only at he
  convert he using 1
  · congr 1
    exact Subsingleton.elim _ _
  · funext p
    apply congrArg (fun z => z * η p.2)
    refine Finset.prod_congr rfl (fun i _ => ?_)
    congr 2
    exact Subsingleton.elim _ _

/-- The actual charged terminal plaintext on the original full roster
is the tensor product of its gauge-adjusted local clear copies and
the same external spectator. This applies before any selected rows
and their exact discarded-record decomposition are chosen. -/
theorem mbqcOriginalRosterTerminalCoherentProduct {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : mbqcPlanEdgeRounds plans ≤ k)
    (hCols : ∀ i : I plans, 0 < plans[i].shape.columns)
    (w : MBQCOriginalRosterCoherentSide n plans S k) (v : ∀ i, MBQCOriginalCopyFactor plans k i) (η : S → ℂ)
    (hClear : w.clear = mbqcOriginalRosterClearProduct (fun i => (v i).clear) η)
    (hCharge : w.charge = fun i => (v i).charge) :
    let E := mbqcOriginalRosterTerminalFlatEquiv plans S hk hCols
    let F := mbqcOriginalRosterTerminalFlatCharacters plans hk hCols
    mbqcOriginalTerminalCharacterGauge (F w.charge) *ᵥ (w.clear ∘ E.symm) =
      fun p => (∏ i, mbqcOriginalRosterTerminalCopyFactor plans hk i (hCols i) (v i) (fun a => p.1 ⟨i,a⟩)) * η p.2 := by
  intro E F
  let EI i := mbqcOriginalRosterTerminalVertex plans hk i (hCols i)
  let plain i (u : R plans i → Bool) := (v i).clear (u ∘ EI i)
  let charge (x : Rows plans) := (v x.1).charge ((EI x.1).symm x.2)
  have hPlain : w.clear ∘ E.symm =
      fun p => (∏ i, plain i (fun a => p.1 ⟨i,a⟩)) * η p.2 := by
    rw [hClear]
    rfl
  have hF : F w.charge = charge := by
    rw [hCharge]
    rfl
  rw [hPlain,hF]
  let T := fun p : (Rows plans → Bool) × S =>
    (∏ i, (mbqcOriginalTerminalCopyGauge (fun a => charge ⟨i,a⟩) *ᵥ plain i) (fun a => p.1 ⟨i,a⟩)) * η p.2
  refine Eq.trans (b := T) ?_ ?_
  · exact gaugeProduct_withEnumeration (J := I plans) (A := R plans) charge plain η _ (fun _ => inferInstance)
  funext p
  apply congrArg (fun z => z * η p.2)
  apply Finset.prod_congr rfl
  intro i _
  unfold mbqcOriginalRosterTerminalCopyFactor
  rfl

/-- The two source arms have precisely the same terminal clear copy
factor outside their specified damaged copies when their native input
and supported Fourier choices coincide. The comparison uses the same
actual independent decoded record, not a correspondence of norms. -/
theorem mbqcOriginalRosterRecordedTerminalCopy_agrees {n k h : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ)
    (mode : I plans → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (pauli : ∀ j, Word (mbqcOriginalRosterCuts plans S cap mode step j) × Word (mbqcOriginalRosterCuts plans S cap mode step j))
    (b b' : ℕ → Bool) (hTime : k+h ≤ mbqcPlanEdgeRounds plans)
    (hEnd : mbqcPlanEdgeRounds plans ≤ physicalReadPathEnd k h)
    (hCols : ∀ i : I plans, 0 < plans[i].shape.columns)
    (damagedLeft damagedRight : Finset (I plans))
    (left right : ∀ i, MBQCOriginalCopyFactor plans k i)
    (hInit : ∀ i ∉ damagedLeft ∪ damagedRight, left i = right i)
    (hBit : ∀ i ∉ damagedLeft ∪ damagedRight, ∀ j, k ≤ j → j < k+h →
      mbqcOriginalGraphRecordOwner plans j = some i → b j = b' j) :
    let m j := (mbqcOriginalRosterCuts plans S cap mode step j).width
    let owner := mbqcOriginalGraphRecordOwner plans
    let next := mbqcOriginalRecordedFactorAdvance plans cap mode step raw angle pauli b
    let next' := mbqcOriginalRecordedFactorAdvance plans cap mode step raw angle pauli b'
    ∀ i ∉ damagedLeft ∪ damagedRight,
    ∀ d : MBQCOriginalCopyChoices (fun j => MBQCOriginalAddressedWord owner m j i) k h,
      mbqcOriginalRosterTerminalCopyFactor plans hEnd i (hCols i)
        (mbqcOriginalAddressedRecordRun owner m next i k h d (left i)) =
      mbqcOriginalRosterTerminalCopyFactor plans hEnd i (hCols i)
        (mbqcOriginalAddressedRecordRun owner m next' i k h d (right i)) := by
  intro m owner next next' i hi d
  rw [← hInit i hi]
  exact congrArg (mbqcOriginalRosterTerminalCopyFactor plans hEnd i (hCols i))
    (mbqcOriginalRosterRecordedCopy_agrees plans cap mode step raw angle pauli b b' k h hTime i (hBit i hi) (left i) d)

end

end QSampVerif
