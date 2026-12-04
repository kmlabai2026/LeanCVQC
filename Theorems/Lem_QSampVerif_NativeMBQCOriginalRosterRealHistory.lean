import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterRealCut
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterChronology
import Theorems.Lem_QSampVerif_NativeMBQCFramedHistories
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalChart

set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 9970

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection Distillation MBQCRealTrajectory
open scoped Classical Matrix

noncomputable section

namespace MBQCOriginalRosterRealRecords

variable {plans : List MBQCCopyPlan} (T : MBQCOriginalRosterRealRecords plans)

private abbrev Label {n k : ℕ} {S : Type*} {step : RoundStep n} (D : MBQCOriginalRosterCut plans S k step) :=
  NativeMeasuredWord D.width × NativeMeasuredWord D.width
private abbrev Word {n k : ℕ} {S : Type*} {step : RoundStep n} (D : MBQCOriginalRosterCut plans S k step) :=
  NativeMeasuredWord D.width

private theorem rosterCut_at {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n) :
    mbqcOriginalRosterCuts plans S cap mode step k = mbqcOriginalRosterCutAt plans S hk cap mode (step k) := by
  rw [mbqcOriginalRosterCuts,dif_pos hk]

/-- Read the original Pauli and decoder labels at one global measured
clock in the logical copy's exact local cut chart. -/
def stepAgreesAt {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (good : Fin plans.length → Prop)
    (q : Label (mbqcOriginalRosterCuts plans S cap mode step k))
    (d : Word (mbqcOriginalRosterCuts plans S cap mode step k)) : Prop :=
  ∀ hk : k < mbqcPlanEdgeRounds plans, good (mbqcOriginalEdgeCopy plans hk) →
    T.stepAgrees (S := S) hk cap mode (step k) ((congrArg Label (rosterCut_at hk cap mode step)).mp q)
      ((congrArg Word (rosterCut_at hk cap mode step)).mp d)

/-- The whole native decoded history agrees with the logical real-copy
records at exactly the original participating measured cuts. -/
def historyAgrees {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (good : Fin plans.length → Prop) :
    (k h : ℕ) →
      FutureUseMasks (fun j => (mbqcOriginalRosterCuts plans S cap mode step j).width) k h →
      NativeFramedOutcomes (fun j => (mbqcOriginalRosterCuts plans S cap mode step j).width)
        (fun j => (mbqcOriginalRosterCuts plans S cap mode step j).accept) k h → Prop
  | _,0,_,_ => True
  | k,h+1,q,d => T.stepAgreesAt (S := S) cap mode step good q.1 d.1.val ∧
      historyAgrees (S := S) cap mode step good (k+1) h q.2 d.2

private theorem clearStep_reindex {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n)
    (good : Fin plans.length → Prop)
    (hMode : ∀ j, good j → mode j = fun a b => .real (T.angles j a b))
    (u : ∀ j, MBQCOriginalRosterCopyWords plans k j → ℂ) (η : S → ℂ)
    (hInput : ∀ j, good j → u j = T.factor k j)
    (D : MBQCOriginalRosterCut plans S k s) (hD : D = mbqcOriginalRosterCutAt plans S hk cap mode s)
    (q : Label D) (d : Word D)
    (hTrace : good (mbqcOriginalEdgeCopy plans hk) →
      T.stepAgrees (S := S) hk cap mode s ((congrArg Label hD).mp q) ((congrArg Word hD).mp d)) :
    ∃ v : ∀ j, MBQCOriginalRosterCopyWords plans (k+1) j → ℂ,
      D.clear (mbqcOriginalRosterClearProduct u η) q d = mbqcOriginalRosterClearProduct v η ∧
      ∀ j, good j → v j = T.factor (k+1) j := by
  subst D
  exact T.clearStep hk cap mode s good hMode u η hInput q d hTrace

/-- Every complete original accepted decoded path realizes all of its
unaffected real-copy factors together, alongside arbitrary other native
copy factors and the unchanged reference. -/
theorem clearPath {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (good : Fin plans.length → Prop) (hMode : ∀ j, good j → mode j = fun a b => .real (T.angles j a b))
    (k h : ℕ) (hTime : k+h ≤ mbqcPlanEdgeRounds plans)
    (u : ∀ j, MBQCOriginalRosterCopyWords plans k j → ℂ) (η : S → ℂ)
    (hInput : ∀ j, good j → u j = T.factor k j) :
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let accept j := (D j).accept
    ∀ (q : FutureUseMasks m k h) (d : NativeFramedOutcomes m accept k h),
      T.historyAgrees (S := S) cap mode step good k h q d →
      ∃ v : ∀ j, MBQCOriginalRosterCopyWords plans (physicalReadPathEnd k h) j → ℂ,
        nativeFramedClearPath accept (fun j => (D j).clear) k h q d (mbqcOriginalRosterClearProduct u η) =
          mbqcOriginalRosterClearProduct v η ∧
        ∀ j, good j → v j = T.factor (physicalReadPathEnd k h) j := by
  induction h generalizing k with
  | zero =>
    intro D m accept q d _
    exact ⟨u,rfl,hInput⟩
  | succ h ih =>
    intro D m accept q d hTrace
    obtain ⟨q,qs⟩ := q
    obtain ⟨d,ds⟩ := d
    have hk : k < mbqcPlanEdgeRounds plans := by omega
    have hOne : T.stepAgreesAt (S := S) cap mode step good q d.val := hTrace.1
    have hTail : T.historyAgrees (S := S) cap mode step good (k+1) h qs ds := hTrace.2
    obtain ⟨v,hV,hState⟩ := T.clearStep_reindex hk cap mode (step k) good hMode u η hInput
      (D k) (rosterCut_at hk cap mode step) q d.val (hOne hk)
    obtain ⟨w,hW,hGood⟩ := ih (k+1) (by omega) v hState qs ds hTail
    refine ⟨w,?_,hGood⟩
    change nativeFramedClearPath accept (fun j => (D j).clear) (k+1) h qs ds
      ((D k).clear (mbqcOriginalRosterClearProduct u η) q d.val) = _
    rw [hV]
    exact hW

private theorem terminalVertex_row {k : ℕ} (hk : mbqcPlanEdgeRounds plans ≤ k)
    (j : Fin plans.length) (hc : 0 < plans[j].shape.columns) (v : MBQCOriginalRosterVertex plans k j) :
    (mbqcOriginalRosterTerminalVertex plans hk j hc v).val = v.val.1.val := by
  let edges := brickworkEdges plans[j].shape.rows plans[j].shape.columns
  have ht : edges.take (mbqcOriginalCopyProgress plans k j) = edges := by
    rw [mbqcOriginalCopyProgress_terminal plans hk j]
    exact List.take_length
  change (((Equiv.cast (congrArg (MBQCOriginalLiveVertex plans[j].shape.rows plans[j].shape.columns) ht)) v).val.1).val = _
  exact congrArg (fun z : Fin plans[j].shape.rows × Fin plans[j].shape.columns => z.1.val)
    (mbqcOriginalLiveCast_address ht v)

private theorem realCopyTerminal {rows cols k : ℕ} (hk : k = (brickworkEdges rows cols).length)
    (hc : 0 < cols) (angle : ℕ → ℕ → ZMod 8) (u : QState rows)
    (flip sign decoded : Fin rows → Fin cols → Bool) (p : MBQCOriginalCopyBasis rows cols Unit k) :
    mbqcOriginalRealLive hc (mbqcOriginalRealLogicalPrefix angle flip sign decoded u k) p =
      mbqcOriginalRealLogicalPrefix angle flip sign decoded u (brickworkEdges rows cols).length
        (fun row => p.1 (mbqcOriginalRealFront rows cols k hc row)) := by
  subst k
  exact mbqcOriginalRealLive_terminal hc _ p

/-- At the original retained terminal bank the real factor is exactly
its completed logical circuit, with the same physical row chart. -/
theorem factor_terminal {k : ℕ} (hk : mbqcPlanEdgeRounds plans ≤ k) (j : Fin plans.length)
    (p : Fin plans[j].shape.rows → Bool) :
    let hCol := T.positiveColumns j
    let E := mbqcOriginalRosterTerminalVertex plans hk j hCol
    T.factor k j (p ∘ E) =
      mbqcOriginalRealLogicalPrefix (T.angles j) (T.flip j) (T.sign j) (T.decoded j) (T.input j)
        (brickworkEdges plans[j].shape.rows plans[j].shape.columns).length p := by
  intro hc E
  let r := mbqcOriginalCopyProgress plans k j
  have hEnd := mbqcOriginalCopyProgress_terminal plans hk j
  have hTerminal := realCopyTerminal hEnd hc (T.angles j) (T.input j) (T.flip j) (T.sign j) (T.decoded j) (p ∘ E,())
  change T.factor k j (p ∘ E) = _ at hTerminal
  have hRows : (fun i : Fin plans[j].shape.rows =>
      (p ∘ E) (mbqcOriginalRealFront plans[j].shape.rows plans[j].shape.columns r hc i)) = p := by
    funext i
    change p (E (mbqcOriginalRealFront plans[j].shape.rows plans[j].shape.columns r hc i)) = p i
    congr 1
    exact Fin.ext (terminalVertex_row hk j hc _)
  rw [hTerminal,hRows]

end MBQCOriginalRosterRealRecords

end

end QSampVerif
