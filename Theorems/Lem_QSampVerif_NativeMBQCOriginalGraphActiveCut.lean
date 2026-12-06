import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCoherentHistory

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 10200

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

private abbrev W {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

private theorem coherentLaw_eval_transport {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*}
    [Fintype S] [DecidableEq S] {s : RoundStep n} {raw : Qubits s.outW.length}
    (X Y : MBQCOriginalRosterCut plans S k s) (h : X = Y) (F : Y.CoherentLaw raw)
    (a : X.Angle) (u : MBQCOriginalRosterCoherentSide n plans S k) (q : W X × W X) (d : W X) (b : Bool) :
    let f := Equiv.cast (congrArg MBQCOriginalRosterCut.Angle h)
    let e := Equiv.cast (congrArg W h)
    (h.symm ▸ F : X.CoherentLaw raw).nextSide a u q d b = F.nextSide (f a) u (e q.1,e q.2) (e d) b := by
  subst X
  rfl

/-- The total graph advance agrees with its typed active cut, carrying
all original public and decoded letters through the native chart. -/
theorem mbqcOriginalRosterCoherentAdvance_activeCut {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (u : MBQCOriginalRosterCoherentSide n plans S k)
    (q : W (mbqcOriginalRosterCuts plans S cap mode step k) × W (mbqcOriginalRosterCuts plans S cap mode step k))
    (d : W (mbqcOriginalRosterCuts plans S cap mode step k)) (b : Bool) :
    let X := mbqcOriginalRosterCuts plans S cap mode step k
    let C := mbqcOriginalRosterCutAt plans S hk cap mode (step k)
    let h : X = C := by unfold X C; rw [mbqcOriginalRosterCuts,dif_pos hk]
    let f := Equiv.cast (congrArg MBQCOriginalRosterCut.Angle h)
    let e := Equiv.cast (congrArg W h)
    mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle k u q d b =
      mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode (step k) (raw k) (f (angle k)) u (e q.1,e q.2) (e d) b := by
  intro X C h f e
  let F : C.CoherentLaw (raw k) := ⟨mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode (step k) (raw k),
    nativeMBQCOriginalRosterCutAt_coherentAverage plans hk cap mode (step k) (raw k)⟩
  unfold mbqcOriginalRosterCoherentAdvance
  rw [dif_pos hk]
  exact coherentLaw_eval_transport X C h F (angle k) u q d b

end QSampVerif
