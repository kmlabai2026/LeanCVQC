import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentRealCut
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentClearHistory
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterRealHistory

set_option autoImplicit false
set_option maxHeartbeats 8300000
set_option maxRecDepth 12800

namespace QSampVerif.MBQCOriginalRosterRealRecords

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev W {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

/-- The original branch still carries the native clear factor of every
uncharged real copy outside the source and Pauli exceptions, or vanishes. -/
def carriesCleanCopies {plans : List MBQCCopyPlan} {n k : ℕ} {S : Type*}
    (T : MBQCOriginalRosterRealRecords plans) (good : Fin plans.length → Prop) (η : S → ℂ)
    (w : MBQCOriginalRosterCoherentSide n plans S k) : Prop :=
  w.clear = 0 ∨ ∃ u : ∀ j, MBQCOriginalRosterCopyWords plans k j → ℂ,
    w.clear = mbqcOriginalRosterClearProduct u η ∧ ∀ j, good j → u j = T.factor k j ∧ w.charge j = 0

private theorem clear_zero_of_mass_le_zero {A : Type*} [Fintype A] (φ : A → ℂ) (h : bornWeight φ ≤ 0) :
    φ = 0 := by
  funext i
  have hi : ‖φ i‖ ^ 2 ≤ 0 := (Finset.single_le_sum
    (f := fun j : A => ‖φ j‖ ^ 2) (fun j _ => sq_nonneg ‖φ j‖) (Finset.mem_univ i)).trans h
  have hZ : ‖φ i‖ = 0 := by nlinarith [norm_nonneg (φ i)]
  exact norm_eq_zero.mp hZ

private theorem coherentClearStep_carriesCleanCopies {plans : List MBQCCopyPlan}
    (T : MBQCOriginalRosterRealRecords plans) {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) (raw : Qubits s.outW.length)
    (a : (mbqcOriginalRosterCutAt plans S hk cap mode s).Angle)
    (good : Fin plans.length → Prop) (hMode : ∀ j, good j → mode j = fun r c => .real (T.angles j r c))
    (η : S → ℂ) (w : MBQCOriginalRosterCoherentSide n plans S k) (hIn : T.carriesCleanCopies good η w) :
    let D := mbqcOriginalRosterCutAt plans S hk cap mode s
    let i := mbqcOriginalEdgeCopy plans hk
    ∀ (q : W D × W D) (d : W D) (b : Bool), d ∈ D.accept →
      (good i → T.stepAgrees (S := S) hk cap mode s q d) →
      T.carriesCleanCopies good η (mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode s raw a w q d b) := by
  intro D i q d b hAccept hTrace
  let advance := mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode s raw a w q
  rcases hIn with hZero | ⟨u,hClear,hGood⟩
  · refine Or.inl (clear_zero_of_mass_le_zero _ ?_)
    have hStep := mbqcOriginalRosterCutAt_coherent_clear_mass_le plans hk cap mode s raw a w q b
    have hSum : bornWeight (advance d b).clear ≤ ∑ bit ∈ D.accept, bornWeight (advance bit b).clear :=
      Finset.single_le_sum (fun bit _ => Finset.sum_nonneg (fun p _ => sq_nonneg ‖(advance bit b).clear p‖)) hAccept
    have hN : bornWeight w.clear = 0 := by
      rw [hZero]
      simp [bornWeight]
    exact hSum.trans (hStep.trans_eq hN)
  · obtain ⟨v,hClear',hStep⟩ := T.coherentClearStep hk cap mode s raw a w u η hClear good hMode
      (fun j hj => (hGood j hj).1) (fun j hj => (hGood j hj).2) q d b hTrace
    by_cases bad : good i ∧ b = true
    · apply Or.inl
      rw [hClear']
      have hFactor : v i = 0 := (hStep i bad.1).2.trans (if_pos ⟨rfl,bad.2⟩)
      funext p
      unfold mbqcOriginalRosterClearProduct
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i,hFactor,Pi.zero_apply,zero_mul,zero_mul]
      rfl
    · refine Or.inr ⟨v,hClear',fun j hj => ?_⟩
      obtain ⟨hCharge,hFactor⟩ := hStep j hj
      have hNo : ¬ (j = i ∧ b = true) := by
        rintro ⟨rfl,hb⟩
        exact bad ⟨hj,hb⟩
      exact ⟨hFactor.trans (if_neg hNo),hCharge⟩

private theorem coherentStepAt_carriesCleanCopies {plans : List MBQCCopyPlan}
    (T : MBQCOriginalRosterRealRecords plans) {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : Qubits (step k).outW.length)
    (good : Fin plans.length → Prop) (hMode : ∀ j, good j → mode j = fun r c => .real (T.angles j r c))
    (η : S → ℂ) (w : MBQCOriginalRosterCoherentSide n plans S k) (hIn : T.carriesCleanCopies good η w) :
    let D := mbqcOriginalRosterCuts plans S cap mode step k
    ∀ (a : D.Angle) (q : W D × W D) (d : W D) (b : Bool), d ∈ D.accept →
      T.stepAgreesAt (S := S) cap mode step good q d →
      T.carriesCleanCopies good η ((mbqcOriginalRosterCuts_coherentLaw (S := S) plans hk cap mode step raw).nextSide a w q d b) := by
  intro D a q d b hAccept hTrace
  let C := mbqcOriginalRosterCutAt plans S hk cap mode (step k)
  have hCut : D = C := by unfold D C; rw [mbqcOriginalRosterCuts,dif_pos hk]
  let law : C.CoherentLaw raw := ⟨mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode (step k) raw,
    nativeMBQCOriginalRosterCutAt_coherentAverage plans hk cap mode (step k) raw⟩
  have hMove (X : MBQCOriginalRosterCut plans S k (step k)) (he : X = C) (a₀ : X.Angle)
      (q₀ : W X × W X) (d₀ : W X) (hA : d₀ ∈ X.accept)
      (hT : good (mbqcOriginalEdgeCopy plans hk) →
        T.stepAgrees (S := S) hk cap mode (step k) ((congrArg (fun Y => W Y × W Y) he).mp q₀)
          ((congrArg W he).mp d₀)) :
      T.carriesCleanCopies good η ((he.symm ▸ law : X.CoherentLaw raw).nextSide a₀ w q₀ d₀ b) := by
    subst X
    exact T.coherentClearStep_carriesCleanCopies hk cap mode (step k) raw a₀ good hMode η w hIn q₀ d₀ b hA hT
  exact hMove D hCut a q d hAccept (hTrace hk)

/-- Through the complete native charged roster, each retained
undamaged real copy has its exact native factored plaintext on every
nonvanishing branch, with arbitrary coherent factors at the exceptions. -/
theorem coherentClearPath {plans : List MBQCCopyPlan} (T : MBQCOriginalRosterRealRecords plans)
    {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (good : Fin plans.length → Prop) (hMode : ∀ j, good j → mode j = fun r c => .real (T.angles j r c))
    (η : S → ℂ) (k h : ℕ) (hTime : k+h ≤ mbqcPlanEdgeRounds plans)
    (w : MBQCOriginalRosterCoherentSide n plans S k) (hIn : T.carriesCleanCopies good η w) :
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let accept j := (D j).accept
    let advance := mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle
    ∀ (q : FutureUseMasks m k h) (d : NativeFramedOutcomes m accept k h)
      (b : MBQCOriginalCopyChoices (fun _ => Bool) k h),
      T.historyAgrees (S := S) cap mode step good k h q d →
      T.carriesCleanCopies good η (nativeOriginalCoherentSidePath m accept advance k h q d b w) := by
  induction h generalizing k with
  | zero =>
    intro D m accept advance q d b _
    exact hIn
  | succ h ih =>
    intro D m accept advance q d b hTrace
    obtain ⟨q,qs⟩ := q
    obtain ⟨d,ds⟩ := d
    obtain ⟨b,bs⟩ := b
    have hk : k < mbqcPlanEdgeRounds plans := by omega
    let next := advance k w q d.val b
    have hNext : T.carriesCleanCopies good η next := by
      change T.carriesCleanCopies good η (mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle k w q d.val b)
      rw [mbqcOriginalRosterCoherentAdvance,dif_pos hk]
      exact T.coherentStepAt_carriesCleanCopies hk cap mode step (raw k) good hMode η w hIn
        (angle k) q d.val b d.property hTrace.1
    exact ih (k+1) (by omega) next hNext qs ds bs hTrace.2

end

end QSampVerif.MBQCOriginalRosterRealRecords
