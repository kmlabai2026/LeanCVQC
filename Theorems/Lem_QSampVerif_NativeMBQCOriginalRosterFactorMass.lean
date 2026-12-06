import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterFactorAdvance
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentClearMass

set_option autoImplicit false
set_option maxHeartbeats 7100000
set_option maxRecDepth 11700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev V (plans : List MBQCCopyPlan) (i : Fin plans.length) (r : ℕ) :=
  MBQCOriginalLiveVertex plans[i].shape.rows plans[i].shape.columns
    ((brickworkEdges plans[i].shape.rows plans[i].shape.columns).take r)

private abbrev W {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

/-- With every real Pauli and Fourier label fixed, the normalized
recorded local factor of the addressed original copy contracts
over its exact admitted private decoded word. -/
theorem mbqcOriginalRosterActiveFactor_mass_le {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) (raw : Qubits s.outW.length)
    (a : (mbqcOriginalRosterCutAt plans S hk cap mode s).Angle)
    (q : W (mbqcOriginalRosterCutAt plans S hk cap mode s) × W (mbqcOriginalRosterCutAt plans S hk cap mode s))
    (b : Bool) (u : MBQCOriginalCopyFactor plans k (mbqcOriginalEdgeCopy plans hk)) :
    let D := mbqcOriginalRosterCutAt plans S hk cap mode s
    (∑ d ∈ D.accept, bornWeight (mbqcOriginalRosterActiveFactor (S := S) plans hk cap mode s raw a q d b u).clear) ≤
      bornWeight u.clear := by
  intro D
  let i := mbqcOriginalEdgeCopy plans hk
  let r := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
  let before := Equiv.cast (congrArg (V plans i) (mbqcOriginalCopyProgress_current plans hk).1)
  let after := Equiv.cast (congrArg (V plans i) (mbqcOriginalCopyProgress_current plans hk).2)
  let angles := mbqcOriginalCopyAngles plans[i].shape.rows plans[i].shape.columns r 1 (a,())
  let state : MBQCOriginalCopyCoherentSide n plans[i].shape.rows plans[i].shape.columns Unit r :=
    ⟨0,fun p => u.clear (p.1 ∘ before),u.charge ∘ before.symm⟩
  let move (d : W D) := mbqcOriginalCopyCoherentAdvance state cap s raw (mode i) angles q d b
  let E := (Equiv.prodUnique (V plans i r → Bool) Unit).trans (Equiv.arrowCongr before.symm (Equiv.refl Bool))
  let F := (Equiv.arrowCongr after (Equiv.refl Bool)).trans (Equiv.prodUnique (V plans i (r+1) → Bool) Unit).symm
  have hInput : bornWeight state.clear = bornWeight u.clear := mbqcBornWeight_reindex E u.clear
  have hOutput (d : W D) :
      bornWeight (mbqcOriginalRosterActiveFactor (S := S) plans hk cap mode s raw a q d b u).clear =
        bornWeight (move d).clear := by
    have h := mbqcBornWeight_reindex F (move d).clear
    change bornWeight (fun p => (move d).clear (p ∘ after.symm,())) = _ at h
    exact h
  simp only [hOutput]
  exact (mbqcOriginalCopyCoherentAdvance_clear_mass_le (mbqcOriginalEdgeCopy_at plans hk) state cap s raw (mode i)
    angles q b).trans_eq hInput

/-- Idle original copies preserve their local clear norm exactly. -/
theorem mbqcOriginalRosterIdleFactor_mass {k : ℕ} (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans)
    (i : Fin plans.length) (hi : i ≠ mbqcOriginalEdgeCopy plans hk) (u : MBQCOriginalCopyFactor plans k i) :
    bornWeight (mbqcOriginalRosterIdleFactor plans hk i hi u).clear = bornWeight u.clear := by
  let E := Equiv.cast (congrArg (V plans i) (mbqcOriginalCopyProgress_away plans hk i hi))
  exact mbqcBornWeight_reindex (Equiv.arrowCongr E (Equiv.refl Bool)) u.clear

end

end QSampVerif
