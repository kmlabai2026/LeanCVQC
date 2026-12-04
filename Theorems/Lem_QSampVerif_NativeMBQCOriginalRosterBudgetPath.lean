import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterBudgetReplay
import Theorems.Lem_QSampVerif_NativeMBQCInterleavedTables
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterReplayHistory
import Theorems.Lem_QSampVerif_NativeMBQCFramedHistories

set_option autoImplicit false
set_option maxHeartbeats 5900000
set_option maxRecDepth 9750

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection Distillation
open scoped Matrix Classical

private def zeroLabel {A B : Type*} (L : NativeMBQCReferenceLayout A B) : L.Label :=
  match L with
  | .raw _ => ()
  | .measured _ => (0,0)

private theorem graphCut_at {n : ℕ} (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (k : ℕ) (hk : k < mbqcPlanEdgeRounds plans) :
    mbqcOriginalRosterCuts plans S cap mode step k = mbqcOriginalRosterCutAt plans S hk cap mode (step k) := by
  rw [mbqcOriginalRosterCuts,dif_pos hk]

private def cutLabel {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {step : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k step) : Type := NativeMeasuredWord D.width × NativeMeasuredWord D.width

/-- The physical public inverse at an original graph clock, from its
literal finite reindexed angle tape. -/
noncomputable def mbqcOriginalRosterGraphBudgetUndo {n : ℕ} (plans : List MBQCCopyPlan) (S : Type*)
    [Fintype S] [DecidableEq S] (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (k : ℕ) (a : (mbqcOriginalRosterCuts plans S cap mode step k).Angle) :
    Matrix (MBQCOriginalRosterBasis plans S k) (MBQCOriginalRosterBasis plans S k) ℂ :=
  if hk : k < mbqcPlanEdgeRounds plans then
    mbqcOriginalRosterBudgetUndo plans S hk ((congrArg MBQCOriginalRosterCut.Angle (graphCut_at plans S cap mode step k hk)).mp a)
  else 1

theorem mbqcOriginalRosterGraphBudgetUndo_isometry {n : ℕ} (plans : List MBQCCopyPlan) (S : Type*)
    [Fintype S] [DecidableEq S] (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (k : ℕ) (a : (mbqcOriginalRosterCuts plans S cap mode step k).Angle) :
    let U := mbqcOriginalRosterGraphBudgetUndo plans S cap mode step k a
    Uᴴ * U = 1 := by
  dsimp only
  unfold mbqcOriginalRosterGraphBudgetUndo
  split
  · rename_i hk
    exact mbqcOriginalRosterBudgetUndo_isometry plans S hk _
  · simp

/-- Reindex the measured label of an original graph cut into the label
of the same complete native reference-budget history. -/
noncomputable def mbqcOriginalRosterGraphBudgetLabel {n : ℕ} (plans : List MBQCCopyPlan) (S : Type*)
    [Fintype S] [DecidableEq S] (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (k : ℕ) (q : cutLabel (mbqcOriginalRosterCuts plans S cap mode step k)) :
    (mbqcOriginalRosterReferenceLayout plans S k).Label :=
  if hk : k < mbqcPlanEdgeRounds plans then
    mbqcOriginalRosterBudgetLabel plans S hk ((congrArg cutLabel (graphCut_at plans S cap mode step k hk)).mp q)
  else zeroLabel (mbqcOriginalRosterReferenceLayout plans S k)

private theorem graphCut_cipher_transport {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*}
    {step : RoundStep n} {D E : MBQCOriginalRosterCut plans S k step} (h : D = E)
    (a : D.Angle) (q : cutLabel D) (raw : Qubits step.outW.length) (G : Matrix (Qubits n) (MBQCOriginalRosterBasis plans S k) ℂ) :
    let b := (congrArg MBQCOriginalRosterCut.Angle h).mp a
    let p := (congrArg cutLabel h).mp q
    D.message a = E.message b ∧ D.cipher raw a G q = E.cipher raw b G p := by
  subst E
  exact ⟨rfl,rfl⟩

private theorem graphCut_budget {n : ℕ} (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (k : ℕ) (hk : k < mbqcPlanEdgeRounds plans)
    (a : (mbqcOriginalRosterCuts plans S cap mode step k).Angle) (q : cutLabel (mbqcOriginalRosterCuts plans S cap mode step k))
    (raw : Qubits (step k).outW.length) (G : Matrix (Qubits n) (MBQCOriginalRosterBasis plans S k) ℂ) :
    let D := mbqcOriginalRosterCuts plans S cap mode step k
    let U := mbqcOriginalRosterGraphBudgetUndo plans S cap mode step k a
    let label := mbqcOriginalRosterGraphBudgetLabel plans S cap mode step k q
    D.cipher raw a G q = (mbqcOriginalRosterReferenceLayout plans S k).directBranch (step k) cap (D.message a) G
      U label raw := by
  intro D U label
  let E := mbqcOriginalRosterCutAt plans S hk cap mode (step k)
  let hD : D = E := graphCut_at plans S cap mode step k hk
  let b : MBQCOriginalRosterCutAngle plans hk := (congrArg MBQCOriginalRosterCut.Angle hD).mp a
  let p : MBQCOriginalRosterCutWord plans hk × MBQCOriginalRosterCutWord plans hk := (congrArg cutLabel hD).mp q
  have hCut := graphCut_cipher_transport hD a q raw G
  have hUndo : U = mbqcOriginalRosterBudgetUndo plans S hk b := by
    unfold U mbqcOriginalRosterGraphBudgetUndo
    rw [dif_pos hk]
  have hLabel : label = mbqcOriginalRosterBudgetLabel plans S hk p := by
    unfold label mbqcOriginalRosterGraphBudgetLabel
    rw [dif_pos hk]
  rw [hCut.1,hCut.2,hUndo,hLabel]
  exact mbqcOriginalRosterCutAt_cipher_budget plans hk cap mode (step k) b raw G p

private theorem framedOuterPath_prefix {n : ℕ} {C : ℕ → Type*} {m : ℕ → ℕ}
    (outer : ∀ j, Matrix (Qubits n) (C j) ℂ → (NativeMeasuredWord (m j) × NativeMeasuredWord (m j)) → Matrix (Qubits n) (C (j+1)) ℂ)
    (q : ∀ j, NativeMeasuredWord (m j) × NativeMeasuredWord (m j)) (K : ∀ j, Matrix (Qubits n) (C j) ℂ)
    (k h : ℕ) (hK : ∀ j, k ≤ j → j < k+h → K (j+1) = outer j (K j) (q j)) :
    nativeFramedOuterPath outer k h (MBQCOriginalCopyChoices.padTape q k h) (K k) = K (physicalReadPathEnd k h) := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    change nativeFramedOuterPath outer (k+1) h (MBQCOriginalCopyChoices.padTape q (k+1) h) (outer k (K k) (q k)) = _
    rw [← hK k le_rfl (by omega)]
    exact ih (k+1) (fun j hj hJ => hK j (by omega) (by omega))

private theorem outerColumns_at {n : ℕ} {C : ℕ → Type*} (K : ∀ j, Matrix (Qubits n) (C j) ℂ)
    {a b : ℕ} (h : a = b) : K a = (K b).submatrix id (Equiv.cast (congrArg C h)) := by
  subst b
  rfl

/-- The complete original outer coefficient used by the factored
graph state is the coefficient of its exact native reference-budget
history, with every full raw reply and chronological Pauli label. -/
theorem mbqcOriginalRosterFramedOuterPath_budget {n : ℕ} (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (history : Transcript) (raw : ∀ j, Qubits (step j).outW.length) (h : ℕ) (hTime : h ≤ mbqcPlanEdgeRounds plans)
    (G : Matrix (Qubits n) (MBQCOriginalRosterBasis plans S 0) ℂ) :
    let D := mbqcOriginalRosterCuts plans S cap mode step
    ∀ (a : ∀ j, (D j).Angle) (q : ∀ j, cutLabel (D j)),
    let msg j := (D j).message (a j)
    let undo j := mbqcOriginalRosterGraphBudgetUndo plans S cap mode step j (a j)
    let labels j := mbqcOriginalRosterGraphBudgetLabel plans S cap mode step j (q j)
    let outer j (K : Matrix (Qubits n) (MBQCOriginalRosterBasis plans S j) ℂ) (p : cutLabel (D j)) := (D j).cipher (raw j) (a j) K p
    let layout := mbqcOriginalRosterReferenceLayout plans S
    let path := (nativeMBQCInterleavedArray step layout h).symm (fun j => (labels j.val,raw j.val))
    let Γ := nativeMBQCInterleavedDirectOperator step cap layout (fun tr => msg (tr.length-history.length)) history
      (fun j _ => undo j) G h path
    let e : physicalReadPathEnd 0 h = h := (physicalReadPathEnd_eq_add 0 h).trans (Nat.zero_add h)
    nativeFramedOuterPath outer 0 h (MBQCOriginalCopyChoices.padTape q 0 h) G =
      Γ.submatrix id (Equiv.cast (congrArg (MBQCOriginalRosterBasis plans S) e)) := by
  intro D a q msg undo labels outer layout path Γ e
  let K : (j : ℕ) → Matrix (Qubits n) (MBQCOriginalRosterBasis plans S j) ℂ :=
    Nat.rec G (fun j K => outer j K (q j))
  have hStep (j : ℕ) (hj : j < h) : K (j+1) =
      (layout j).directBranch (step j) cap (msg j) (K j) (undo j) (labels j) (raw j) :=
    graphCut_budget plans S cap mode step j (hj.trans_le hTime) (a j) (q j) (raw j) (K j)
  have hGamma : Γ = K h := nativeMBQCInterleavedDirectOperator_eq_prefix step cap layout msg history
    undo labels raw K h hStep
  have hOuter : nativeFramedOuterPath outer 0 h (MBQCOriginalCopyChoices.padTape q 0 h) G = K (physicalReadPathEnd 0 h) :=
    framedOuterPath_prefix outer q K 0 h (fun _ _ _ => rfl)
  rw [hGamma,hOuter]
  exact outerColumns_at K e

end QSampVerif
