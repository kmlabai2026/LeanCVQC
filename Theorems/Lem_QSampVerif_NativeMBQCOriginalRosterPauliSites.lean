import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterGeometry
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterChronology
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterAcceptance

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection HNTest.RSPMBQCSharedReplay
open scoped Classical

private abbrev off (plans : List MBQCCopyPlan) (k : ℕ) := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2

/-- The publicly scheduled measured width of the original graph at its
actual clock, independent of the private padding or copy choices. -/
noncomputable def mbqcOriginalRosterGraphWidth (plans : List MBQCCopyPlan) (k : ℕ) : ℕ :=
  if hk : k < mbqcPlanEdgeRounds plans then
    let i := mbqcOriginalEdgeCopy plans hk
    mbqcOriginalCopyMeasuredWidth plans[i].shape.rows plans[i].shape.columns (off plans k)
  else 0

theorem mbqcOriginalRosterCuts_public_width {n : ℕ} (plans : List MBQCCopyPlan) (S : Type*)
    [Fintype S] [DecidableEq S] (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (k : ℕ) :
    (mbqcOriginalRosterCuts plans S cap mode step k).width = mbqcOriginalRosterGraphWidth plans k := by
  unfold mbqcOriginalRosterCuts mbqcOriginalRosterGraphWidth
  split
  · rfl
  · rfl

/-- The complete measured-width tape is the same under any hidden
choices with the same public original geometry. -/
theorem mbqcOriginalRosterGraphWidth_geometry {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) :
    mbqcOriginalRosterGraphWidth p = mbqcOriginalRosterGraphWidth q := by
  funext k
  have hSizes := (mbqcOriginalRoster_geometry_clocks h).1
  have hLength : mbqcPlanEdgeRounds p = mbqcPlanEdgeRounds q := congrArg List.sum hSizes
  by_cases hp : k < mbqcPlanEdgeRounds p
  · have hq : k < mbqcPlanEdgeRounds q := hLength ▸ hp
    let i := mbqcOriginalEdgeCopy p hp
    let j := mbqcOriginalEdgeCopy q hq
    have hI : mbqcOriginalRosterGeometryCopies h i = j := mbqcOriginalRosterGeometry_edgeCopy h hp hq
    have hd := (mbqcOriginalRosterGeometry_copy_dimensions h i).trans (congrArg (fun i : Fin q.length => q[i].dimensions) hI)
    have hr : p[i].shape.rows = q[j].shape.rows := congrArg Prod.fst hd
    have hc : p[i].shape.columns = q[j].shape.columns := congrArg Prod.snd hd
    have hOff : off p k = off q k := congrArg (fun s => (mbqcCopyAtRound s k).2) hSizes
    rw [mbqcOriginalRosterGraphWidth,dif_pos hp,mbqcOriginalRosterGraphWidth,dif_pos hq]
    change mbqcOriginalCopyMeasuredWidth p[i].shape.rows p[i].shape.columns (off p k) =
      mbqcOriginalCopyMeasuredWidth q[j].shape.rows q[j].shape.columns (off q k)
    rw [hr,hc,hOff]
  · have hq : ¬ k < mbqcPlanEdgeRounds q := fun hq => hp (hLength.symm ▸ hq)
    rw [mbqcOriginalRosterGraphWidth,dif_neg hp,mbqcOriginalRosterGraphWidth,dif_neg hq]

/-- One native copy's measured graph site refers to one absolute
actual chronological graph address. -/
def mbqcOriginalRosterSiteClock (plans : List MBQCCopyPlan) (i : Fin plans.length)
    (v : Fin plans[i].shape.rows × Fin (plans[i].shape.columns-1)) : ℕ :=
  ((mbqcOriginalEdgeSizes plans).take i.val).sum + brickworkHorizontalRound plans[i].shape.rows v.1.val v.2.val

theorem mbqcOriginalRosterSiteClock_width (plans : List MBQCCopyPlan) (i : Fin plans.length)
    (v : Fin plans[i].shape.rows × Fin (plans[i].shape.columns-1)) :
    mbqcOriginalRosterGraphWidth plans (mbqcOriginalRosterSiteClock plans i v) = 1 := by
  let k := mbqcOriginalRosterSiteClock plans i v
  have hc : v.2.val+1 < plans[i].shape.columns := by have := v.2.isLt; omega
  obtain ⟨hk,hI,hEdge⟩ := mbqcOriginalRosterHorizontal_address_at plans i v.1.val v.2.val v.1.isLt hc
  have hK : k < mbqcPlanEdgeRounds plans := hk
  rw [mbqcOriginalRosterGraphWidth,dif_pos hK]
  let j := mbqcOriginalEdgeCopy plans hK
  have hj : j = i := hI
  let measured (i : Fin plans.length) := mbqcOriginalCopyMeasuredWidth plans[i].shape.rows plans[i].shape.columns (off plans k)
  have hWidth : measured i = 1 := by
    change (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[off plans k]? = some (.horizontal v.1.val v.2.val) at hEdge
    unfold measured mbqcOriginalCopyMeasuredWidth
    rw [hEdge]
  exact (congrArg measured hj).trans hWidth

/-- The X component at a paper trap-test site is the first coordinate
of the measured Pauli label at that exact native graph clock. -/
noncomputable def mbqcOriginalRosterSiteFlip (plans : List MBQCCopyPlan)
    (labels : ∀ k, NativeMeasuredWord (mbqcOriginalRosterGraphWidth plans k) × NativeMeasuredWord (mbqcOriginalRosterGraphWidth plans k))
    (i : Fin plans.length) (v : Fin plans[i].shape.rows × Fin (plans[i].shape.columns-1)) : Bool :=
  let h := mbqcOriginalRosterSiteClock_width plans i v
  let e := finCongr h
  decide ((labels (mbqcOriginalRosterSiteClock plans i v)).1 (e.symm 0) = 1)

end QSampVerif
