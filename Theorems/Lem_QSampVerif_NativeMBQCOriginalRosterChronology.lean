import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCut

set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 9950

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

private noncomputable def mbqcOriginalRosterCutBoundary {n k : ℕ} (plans : List MBQCCopyPlan) (S : Type*)
    (hk : mbqcPlanEdgeRounds plans ≤ k) (s : RoundStep n) : MBQCOriginalRosterCut plans S k s :=
  have hp : (fun j => mbqcOriginalCopyProgress plans k j) = (fun j => mbqcOriginalCopyProgress plans (k+1) j) := by
    funext j
    rw [mbqcOriginalCopyProgress_terminal plans hk,mbqcOriginalCopyProgress_terminal plans (hk.trans (Nat.le_succ _))]
  let e : MBQCOriginalRosterKeys plans k ≃ MBQCOriginalRosterKeys plans (k+1) :=
    Equiv.cast (congrArg (fun pos => ∀ j : Fin plans.length,
      MBQCOriginalLiveVertex plans[j].shape.rows plans[j].shape.columns
        ((brickworkEdges plans[j].shape.rows plans[j].shape.columns).take (pos j)) → MBQCPadWord.Key) hp)
  let _ : Unique (Unit × NativeMeasuredWord 0 × NativeMeasuredWord 0) := uniqueOfSubsingleton ((),0,0)
  { width := 0
    Angle := Unit
    Mask := Unit
    angleFinite := inferInstance
    maskFinite := inferInstance
    keys := fun _ => e.prodCongr (Equiv.ofUnique Unit (Unit × NativeMeasuredWord 0 × NativeMeasuredWord 0))
    message := fun _ => []
    select := fun _ => 0
    accept := ∅
    cipher := fun _ _ _ _ => 0
    clear := fun _ _ _ => 0 }

/-- All original graph cuts, indexed by the absolute preparation
clock. The empty cut provides the family types at the end boundary. -/
noncomputable def mbqcOriginalRosterCuts {n : ℕ} (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n) (k : ℕ) :
    MBQCOriginalRosterCut plans S k (step k) :=
  if hk : k < mbqcPlanEdgeRounds plans then mbqcOriginalRosterCutAt plans S hk cap mode (step k)
  else mbqcOriginalRosterCutBoundary plans S (Nat.le_of_not_gt hk) (step k)

/-- Extend a finite original public angle tape outside its graph
window using the zero instruction of the corresponding cut. -/
noncomputable def mbqcOriginalRosterCuts_defaultAngle {n : ℕ} (plans : List MBQCCopyPlan) (S : Type*)
    [Fintype S] [DecidableEq S] (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (k : ℕ) : (mbqcOriginalRosterCuts plans S cap mode step k).Angle := by
  unfold mbqcOriginalRosterCuts
  split
  · rename_i hk
    let i := mbqcOriginalEdgeCopy plans hk
    let r := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
    exact mbqcOriginalCopyAngles plans[i].shape.rows plans[i].shape.columns r 0 () r
  · exact ()

theorem mbqcOriginalRosterCuts_average {n : ℕ} (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n) (k : ℕ)
    (hk : k < mbqcPlanEdgeRounds plans) : (mbqcOriginalRosterCuts plans S cap mode step k).HasAverage := by
  rw [mbqcOriginalRosterCuts,dif_pos hk]
  exact nativeMBQCOriginalRosterCut_average plans hk cap mode (step k)

/-- Reconstruction of the entire original roster key table from the
public messages, final live keys and the exact consumed pad tape. -/
noncomputable def mbqcOriginalRosterDeferredKeys {n : ℕ} {plans : List MBQCCopyPlan} {S : Type*}
    {step : ℕ → RoundStep n} (D : ∀ j, MBQCOriginalRosterCut plans S j (step j))
    (raw : ∀ j, Qubits (step j).outW.length) (angle : ∀ j, (D j).Angle) (finish : ∀ j, MBQCOriginalRosterKeys plans j) :
    (k h : ℕ) → FutureUseMasks (fun j => (D j).width) k h → MBQCOriginalRosterKeys plans k
  | k,0,_ => finish k
  | k,h+1,(p,t) => ((((D k).keys (raw k)).symm)
      (mbqcOriginalRosterDeferredKeys D raw angle finish (k+1) h t,angle k,p)).1

/-- The full original graph schedule composes the exact density law
on one joint roster, retaining every prover reply and surviving pad. -/
theorem nativeMBQCOriginalRosterSuffix_density {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (finish : ∀ j, MBQCOriginalRosterKeys plans j) (aux : Matrix S S ℂ) (k h : ℕ)
    (hk : k+h ≤ mbqcPlanEdgeRounds plans)
    (G : Matrix (Qubits n) (MBQCOriginalRosterBasis plans S k) ℂ) (ψ : MBQCOriginalRosterBasis plans S k → ℂ) :
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let msg j := (D j).message (angle j)
    let select j := (D j).select
    let accept j := (D j).accept
    let cipher j (K : Matrix (Qubits n) (MBQCOriginalRosterBasis plans S j) ℂ)
        (_ : MBQCOriginalRosterBasis plans S j → ℂ) := (D j).cipher (raw j) (angle j) K
    let clear j := (D j).clear
    let seed (j l : ℕ) (t : FutureUseMasks m j l) (u : MBQCOriginalRosterBasis plans S j → ℂ) :=
      mbqcOriginalRosterPadBank (mbqcOriginalRosterDeferredKeys D raw angle finish j l t) aux *ᵥ u
    (Fintype.card (FutureUseMasks m k h) : ℂ)⁻¹ • (∑ tape : FutureUseMasks m k h,
      nativePacketPhysicalSuffix m step msg raw select accept k h tape (amplitudeDensity (G *ᵥ seed k h tape ψ))) =
    nativeFourFramedSuffix m accept cipher clear (fun j => seed j 0 ()) k h G ψ := by
  intro D m msg select accept cipher clear seed
  apply nativeFourFramedSuffix_eq_original m step msg raw select accept cipher clear seed (mbqcPlanEdgeRounds plans) _ k h hk G ψ
  intro j l hj tail K u
  have hLocal : (D j).HasAverage := mbqcOriginalRosterCuts_average plans S cap mode step j (by omega)
  exact hLocal (raw j) aux (mbqcOriginalRosterDeferredKeys D raw angle finish (j+1) l tail) K u (angle j)

end QSampVerif
