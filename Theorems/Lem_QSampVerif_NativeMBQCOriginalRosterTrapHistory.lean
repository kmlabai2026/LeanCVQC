import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTrapCut
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterPlainHistory

set_option autoImplicit false
set_option maxHeartbeats 6850000
set_option maxRecDepth 10000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection Distillation
open scoped Classical

private abbrev off (plans : List MBQCCopyPlan) (k : ℕ) := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
private noncomputable abbrev TrapFactor (plans : List MBQCCopyPlan) (k : ℕ) (i : Fin plans.length) (color : Bool) (c : ℂ) :=
  fun p : MBQCOriginalRosterCopyWords plans k i => mbqcOriginalTrapLiveProduct plans[i].shape.rows plans[i].shape.columns
    (mbqcOriginalCopyProgress plans k i) color c (p,())

/-- A tested Pauli flip at the exact original horizontal address of a
designated trap copy. Its index is the public chronology, regardless
of the choice of typed measured-word chart. -/
def mbqcOriginalRosterTrapFaultAt (plans : List MBQCCopyPlan) (target : Fin plans.length) (color : Bool)
    (k : ℕ) {m : ℕ} (q : NativeMeasuredWord m × NativeMeasuredWord m) : Prop :=
  ∃ hk : k < mbqcPlanEdgeRounds plans,
    mbqcOriginalEdgeCopy plans hk = target ∧
    ∃ (r c : ℕ) (h : (brickworkEdges plans[mbqcOriginalEdgeCopy plans hk].shape.rows
        plans[mbqcOriginalEdgeCopy plans hk].shape.columns)[off plans k]? = some (.horizontal r c)),
      (TrapCopy.brickColor (mbqcOriginalHorizontalLeft h).val == color) = true ∧ ∃ j, q.1 j = 1

/-- The designated original trap has a tested fault in some cut of this
complete chronological label tape. -/
def mbqcOriginalRosterTrapFaultTape (plans : List MBQCCopyPlan) (target : Fin plans.length) (color : Bool)
    (m : ℕ → ℕ) : (k h : ℕ) → FutureUseMasks m k h → Prop
  | _,0,_ => False
  | k,h+1,(q,t) => mbqcOriginalRosterTrapFaultAt plans target color k q ∨
      mbqcOriginalRosterTrapFaultTape plans target color m (k+1) h t

private theorem liftedWord_eval {a b : ℕ} (h : a = b) (x : NativeMeasuredWord a) (j : Fin a) :
    Equiv.cast (congrArg NativeMeasuredWord h) x (finCongr h j) = x j := by
  subst b
  rfl

private theorem graphHorizontalWord_nonzero {rows cols k r c : ℕ} (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (q : NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)) (hq : ∃ j, q j = 1) :
    nativeMBQCMeasuredBit (mbqcOriginalCopyHorizontalWord h q) = true := by
  obtain ⟨j,hj⟩ := hq
  let w : mbqcOriginalCopyMeasuredWidth rows cols k = 1 := by simp only [mbqcOriginalCopyMeasuredWidth,h]
  have hBit := liftedWord_eval w q j
  have hZero : finCongr w j = (0 : Fin 1) := Subsingleton.elim _ _
  rw [hZero,hj] at hBit
  change decide ((Equiv.cast (congrArg NativeMeasuredWord w) q) 0 = 1) = true
  exact decide_eq_true hBit

private def preservesRosterTrap {n k : ℕ} {S : Type*} {plans : List MBQCCopyPlan}
    {s : RoundStep n} (D : MBQCOriginalRosterCut plans S k s) (target : Fin plans.length) (color : Bool) : Prop :=
  ∀ (u : ∀ i, MBQCOriginalRosterCopyWords plans k i → ℂ) (η : S → ℂ) (α : ℂ),
    u target = TrapFactor plans k target color α →
    ∀ (q : NativeMeasuredWord D.width × NativeMeasuredWord D.width) (d : NativeMeasuredWord D.width),
    d ∈ D.accept →
    ∃ (v : ∀ i, MBQCOriginalRosterCopyWords plans (k+1) i → ℂ) (β : ℂ),
      D.clear (mbqcOriginalRosterClearProduct u η) q d = mbqcOriginalRosterClearProduct v η ∧
      v target = TrapFactor plans (k+1) target color β ∧
      ((α = 0 ∨ mbqcOriginalRosterTrapFaultAt plans target color k q) → β = 0)

private theorem rosterCuts_preservesTrap {n : ℕ} (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (target : Fin plans.length) (color : Bool) (hMode : mode target = (MBQCCopyChoice.trap color).mode)
    (k : ℕ) (hk : k < mbqcPlanEdgeRounds plans) :
    preservesRosterTrap (mbqcOriginalRosterCuts plans S cap mode step k) target color := by
  rw [mbqcOriginalRosterCuts,dif_pos hk]
  intro u η α hTrap q d hAccept
  obtain ⟨v,β,hClear,hNew,hZero⟩ := mbqcOriginalRosterCutAt_trap_product (S := S) plans hk cap mode (step k)
    u η target color α hMode hTrap q d hAccept
  refine ⟨v,β,hClear,hNew,?_⟩
  rintro (hα | ⟨hClock,hCopy,r,c,hEdge,hColor,hNonzero⟩)
  · exact hZero (Or.inl hα)
  · exact hZero (Or.inr ⟨hCopy.symm,r,c,hEdge,hColor,graphHorizontalWord_nonzero hEdge q.1 hNonzero⟩)

private theorem framedPath_preservesTrap {n : ℕ} {S : Type*} {plans : List MBQCCopyPlan} {step : ℕ → RoundStep n}
    (D : ∀ j, MBQCOriginalRosterCut plans S j (step j)) (target : Fin plans.length) (color : Bool)
    (k h : ℕ) (hStep : ∀ j, k ≤ j → j < k+h → preservesRosterTrap (D j) target color)
    (q : FutureUseMasks (fun j => (D j).width) k h)
    (d : NativeFramedOutcomes (fun j => (D j).width) (fun j => (D j).accept) k h)
    (u : ∀ i, MBQCOriginalRosterCopyWords plans k i → ℂ) (η : S → ℂ) (α : ℂ)
    (hStart : u target = fun p => mbqcOriginalTrapLiveProduct plans[target].shape.rows plans[target].shape.columns
      (mbqcOriginalCopyProgress plans k target) color α (p,())) :
    ∃ (v : ∀ i, MBQCOriginalRosterCopyWords plans (physicalReadPathEnd k h) i → ℂ) (β : ℂ),
      nativeFramedClearPath (fun j => (D j).accept) (fun j => (D j).clear) k h q d (mbqcOriginalRosterClearProduct u η) =
        mbqcOriginalRosterClearProduct v η ∧
      v target = TrapFactor plans (physicalReadPathEnd k h) target color β ∧
      ((α = 0 ∨ mbqcOriginalRosterTrapFaultTape plans target color (fun j => (D j).width) k h q) → β = 0) := by
  induction h generalizing k α with
  | zero =>
    exact ⟨u,α,rfl,hStart,fun h => h.elim id False.elim⟩
  | succ h ih =>
    obtain ⟨q,t⟩ := q
    obtain ⟨d,b⟩ := d
    obtain ⟨v,β,hClear,hV,hβ⟩ := hStep k le_rfl (by omega) u η α hStart q d.val d.property
    obtain ⟨w,γ,hRest,hW,hγ⟩ := ih (k+1) (fun j hj hJ => hStep j (by omega) (by omega)) t b v β hV
    refine ⟨w,γ,?_,hW,?_⟩
    · change nativeFramedClearPath (fun j => (D j).accept) (fun j => (D j).clear) (k+1) h t b
        ((D k).clear (mbqcOriginalRosterClearProduct u η) q d.val) = _
      rw [hClear]
      exact hRest
    · rintro (hInitial | hFault)
      · exact hγ (Or.inl (hβ (Or.inl hInitial)))
      · change mbqcOriginalRosterTrapFaultAt plans target color k q ∨ _ at hFault
        exact hFault.elim (fun hHere => hγ (Or.inl (hβ (Or.inr hHere)))) (fun hLater => hγ (Or.inr hLater))

/-- In the actual original joint graph refinement, a tested measured
Pauli flip on any undamaged trap copy kills that complete clear branch. -/
theorem mbqcOriginalRosterFramedClearPath_trap_zero {n : ℕ} (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (target : Fin plans.length) (color : Bool) (hMode : mode target = (MBQCCopyChoice.trap color).mode)
    (k h : ℕ) (hTime : k+h ≤ mbqcPlanEdgeRounds plans)
    (u : ∀ i, MBQCOriginalRosterCopyWords plans k i → ℂ) (η : S → ℂ) (α : ℂ)
    (hStart : u target = fun p => mbqcOriginalTrapLiveProduct plans[target].shape.rows plans[target].shape.columns
      (mbqcOriginalCopyProgress plans k target) color α (p,())) :
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let accept j := (D j).accept
    ∀ (q : FutureUseMasks m k h) (d : NativeFramedOutcomes m accept k h),
      mbqcOriginalRosterTrapFaultTape plans target color m k h q →
        nativeFramedClearPath accept (fun j => (D j).clear) k h q d (mbqcOriginalRosterClearProduct u η) = 0 := by
  intro D _ _ q d hFault
  obtain ⟨v,β,hPath,hV,hZero⟩ := framedPath_preservesTrap D target color k h
    (fun j _ hj => rosterCuts_preservesTrap plans S cap mode step target color hMode j (hj.trans_le hTime)) q d u η α hStart
  have hβ : β = 0 := hZero (Or.inr hFault)
  rw [hPath]
  funext p
  have hV₀ : v target (p.1 target) = 0 := by
    rw [hV,hβ]
    simp only [TrapFactor,mbqcOriginalTrapLiveProduct,zero_mul]
  unfold mbqcOriginalRosterClearProduct
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ target,hV₀,zero_mul,zero_mul]
  rfl

end QSampVerif
