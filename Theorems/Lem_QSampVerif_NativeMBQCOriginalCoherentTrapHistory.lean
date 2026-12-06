import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentTrapCut
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentClearHistory

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 11700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev W {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

private abbrev TrapFactor (plans : List MBQCCopyPlan) (k : ℕ) (i : Fin plans.length) (color : Bool) (c : ℂ) :=
  fun p : MBQCOriginalRosterCopyWords plans k i => mbqcOriginalTrapLiveProduct plans[i].shape.rows plans[i].shape.columns
    (mbqcOriginalCopyProgress plans k i) color c (p,())

private def IsTrapProduct {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*}
    (w : MBQCOriginalRosterCoherentSide n plans S k) (u : ∀ j, MBQCOriginalRosterCopyWords plans k j → ℂ)
    (η : S → ℂ) (target : Fin plans.length) (color : Bool) (c : ℂ) : Prop :=
  w.clear = mbqcOriginalRosterClearProduct u η ∧ w.charge target = 0 ∧ u target = TrapFactor plans k target color c

private def PreservesTrap {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s)
    (next : MBQCOriginalRosterCoherentSide n plans S k → W D × W D → W D → Bool →
      MBQCOriginalRosterCoherentSide n plans S (k+1))
    (target : Fin plans.length) (color : Bool) : Prop :=
  ∀ (w : MBQCOriginalRosterCoherentSide n plans S k)
    (u : ∀ j, MBQCOriginalRosterCopyWords plans k j → ℂ) (η : S → ℂ) (α : ℂ),
    IsTrapProduct w u η target color α →
    ∀ (q : W D × W D) (d : W D) (b : Bool), d ∈ D.accept →
    ∃ (v : ∀ j, MBQCOriginalRosterCopyWords plans (k+1) j → ℂ) (β : ℂ),
      IsTrapProduct (next w q d b) v η target color β ∧
      ((α = 0 ∨ mbqcOriginalRosterTrapFaultAt plans target color k q) → β = 0)

private theorem mbqcOriginalRosterCuts_preservesCoherentTrap {n k : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : Qubits (step k).outW.length) (target : Fin plans.length) (color : Bool)
    (hMode : mode target = (MBQCCopyChoice.trap color).mode)
    (a : (mbqcOriginalRosterCuts plans S cap mode step k).Angle) :
    PreservesTrap (mbqcOriginalRosterCuts plans S cap mode step k)
      ((mbqcOriginalRosterCuts_coherentLaw (S := S) plans hk cap mode step raw).nextSide a) target color := by
  let D := mbqcOriginalRosterCuts plans S cap mode step k
  let E := mbqcOriginalRosterCutAt plans S hk cap mode (step k)
  have hD : D = E := by unfold D E; rw [mbqcOriginalRosterCuts,dif_pos hk]
  let actual : E.CoherentLaw raw := ⟨mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode (step k) raw,
    nativeMBQCOriginalRosterCutAt_coherentAverage plans hk cap mode (step k) raw⟩
  have hActual (a : E.Angle) : PreservesTrap E (actual.nextSide a) target color := by
    intro w u η α h q d b hAccept
    obtain ⟨v,β,hClear,hCharge,hTrap,hZero⟩ := mbqcOriginalRosterCutAt_coherentTrapProduct (S := S)
      plans hk cap mode (step k) raw a w u η target color α hMode h.1 h.2.1 h.2.2 q d b hAccept
    exact ⟨v,β,⟨hClear,hCharge,hTrap⟩,hZero⟩
  have hTransport (X : MBQCOriginalRosterCut plans S k (step k)) (h : X = E) (a : X.Angle) :
      PreservesTrap X ((h.symm ▸ actual : X.CoherentLaw raw).nextSide a) target color := by
    subst X
    exact hActual a
  exact hTransport D hD a

private theorem coherentPath_preservesTrap {n : ℕ} {S : Type*} [Fintype S]
    {plans : List MBQCCopyPlan} {step : ℕ → RoundStep n}
    (D : ∀ j, MBQCOriginalRosterCut plans S j (step j))
    (target : Fin plans.length) (color : Bool) (η : S → ℂ) (k h : ℕ)
    (advance : ∀ j, MBQCOriginalRosterCoherentSide n plans S j → W (D j) × W (D j) → W (D j) → Bool →
      MBQCOriginalRosterCoherentSide n plans S (j+1))
    (hStep : ∀ j, k ≤ j → j < k+h → PreservesTrap (D j) (advance j) target color)
    (q : FutureUseMasks (fun j => (D j).width) k h)
    (d : NativeFramedOutcomes (fun j => (D j).width) (fun j => (D j).accept) k h)
    (b : MBQCOriginalCopyChoices (fun _ => Bool) k h)
    (w : MBQCOriginalRosterCoherentSide n plans S k)
    (u : ∀ i, MBQCOriginalRosterCopyWords plans k i → ℂ) (α : ℂ)
    (hStart : IsTrapProduct w u η target color α) :
    let out := nativeOriginalCoherentSidePath (fun j => (D j).width) (fun j => (D j).accept)
      advance k h q d b w
    ∃ (v : ∀ i, MBQCOriginalRosterCopyWords plans (physicalReadPathEnd k h) i → ℂ) (β : ℂ),
      IsTrapProduct out v η target color β ∧
      ((α = 0 ∨ mbqcOriginalRosterTrapFaultTape plans target color (fun j => (D j).width) k h q) → β = 0) := by
  induction h generalizing k α with
  | zero =>
    exact ⟨u,α,hStart,fun h => h.elim id False.elim⟩
  | succ h ih =>
    obtain ⟨q,qs⟩ := q
    obtain ⟨d,ds⟩ := d
    obtain ⟨b,bs⟩ := b
    have hk : k < k+(h+1) := by omega
    obtain ⟨v,β,hV,hβ⟩ := hStep k le_rfl hk w u η α hStart q d.val b d.property
    obtain ⟨next,γ,hRest,hγ⟩ := ih (k+1) (fun j hj hJ => hStep j (by omega) (by omega))
      qs ds bs (advance k w q d.val b) v β hV
    refine ⟨next,γ,hRest,?_⟩
    rintro (hInitial | hFault)
    · exact hγ (Or.inl (hβ (Or.inl hInitial)))
    · change mbqcOriginalRosterTrapFaultAt plans target color k q ∨ _ at hFault
      exact hFault.elim (fun hHere => hγ (Or.inl (hβ (Or.inr hHere)))) (fun hLater => hγ (Or.inr hLater))

/-- Every complete original charged graph refinement vanishes on a
tested flip in a designated zero-charge trap. Only that copy's input is
required to be the prescribed trap, and all other copies can be charged. -/
theorem mbqcOriginalRosterCoherentSidePath_trap_zero {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (target : Fin plans.length) (color : Bool) (hMode : mode target = (MBQCCopyChoice.trap color).mode)
    (k h : ℕ) (hTime : k+h ≤ mbqcPlanEdgeRounds plans)
    (w : MBQCOriginalRosterCoherentSide n plans S k)
    (u : ∀ i, MBQCOriginalRosterCopyWords plans k i → ℂ) (η : S → ℂ) (α : ℂ)
    (hClear : w.clear = mbqcOriginalRosterClearProduct u η) (hCharge : w.charge target = 0)
    (hStart : u target = fun p => mbqcOriginalTrapLiveProduct plans[target].shape.rows plans[target].shape.columns
      (mbqcOriginalCopyProgress plans k target) color α (p,())) :
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let accept j := (D j).accept
    let advance := mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle
    ∀ (q : FutureUseMasks m k h) (d : NativeFramedOutcomes m accept k h)
      (b : MBQCOriginalCopyChoices (fun _ => Bool) k h),
      mbqcOriginalRosterTrapFaultTape plans target color m k h q →
        (nativeOriginalCoherentSidePath m accept advance k h q d b w).clear = 0 := by
  intro D m accept advance q d b hFault
  have hStep (j : ℕ) (_ : k ≤ j) (hj : j < k+h) : PreservesTrap (D j) (advance j) target color := by
    have ht : j < mbqcPlanEdgeRounds plans := hj.trans_le hTime
    have hNext : advance j =
        (mbqcOriginalRosterCuts_coherentLaw (S := S) plans ht cap mode step (raw j)).nextSide (angle j) := by
      funext w q d b
      simp only [advance,mbqcOriginalRosterCoherentAdvance,dif_pos ht]
    rw [hNext]
    exact mbqcOriginalRosterCuts_preservesCoherentTrap (S := S) plans ht cap mode step (raw j) target color hMode (angle j)
  obtain ⟨v,β,hV,hβ⟩ := coherentPath_preservesTrap D target color η k h advance hStep
    q d b w u α ⟨hClear,hCharge,hStart⟩
  have hZero : β = 0 := hβ (Or.inr hFault)
  rw [hV.1]
  funext p
  have hFactor : v target (p.1 target) = 0 := by
    rw [hV.2.2,hZero]
    simp only [TrapFactor,mbqcOriginalTrapLiveProduct,zero_mul]
  unfold mbqcOriginalRosterClearProduct
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ target,hFactor,zero_mul,zero_mul]
  rfl

end

end QSampVerif
