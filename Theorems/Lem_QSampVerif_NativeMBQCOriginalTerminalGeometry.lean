import Theorems.Lem_QSampVerif_NativeMBQCOriginalCharacterGeometry
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalChart
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalReplay

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 13200

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HNTest.RSPMBQCSharedReplay
open scoped Classical Matrix

noncomputable section

private abbrev Rows (plans : List MBQCCopyPlan) := Σ j : Fin plans.length, Fin plans[j].shape.rows

/-- The terminal conversion uses the same original copy and row index
on every hidden realization of the public roster. -/
def mbqcOriginalRosterGeometryRows {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) : Rows p ≃ Rows q :=
  Equiv.sigmaCongr (mbqcOriginalRosterGeometryCopies h)
    (fun i => finCongr (congrArg Prod.fst (mbqcOriginalRosterGeometry_copy_dimensions h i)))

private theorem terminalRows_eq_of_val_eq (plans : List MBQCCopyPlan) (a b : Rows plans)
    (hCopy : a.1.val = b.1.val) (hRow : a.2.val = b.2.val) : a = b := by
  rcases a with ⟨a,i⟩
  rcases b with ⟨b,j⟩
  have h : a = b := Fin.ext hCopy
  subst b
  exact congrArg (Sigma.mk a) (Fin.ext hRow)

/-- The chronological terminal downgrade sends the same public correction
on the same original physical row in the two rosters. -/
theorem mbqcOriginalTerminalSend_geometry {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (τ : Rows p → ZMod 4) (k : ℕ) :
    mbqcOriginalTerminalSend p τ k = mbqcOriginalTerminalSend q (τ ∘ (mbqcOriginalRosterGeometryRows h).symm) k := by
  have hSizes := (mbqcOriginalRoster_geometry_clocks h).2
  have hCount : (mbqcOriginalTerminalSizes p).sum = (mbqcOriginalTerminalSizes q).sum := congrArg List.sum hSizes
  by_cases hp : k < (mbqcOriginalTerminalSizes p).sum
  · have hq : k < (mbqcOriginalTerminalSizes q).sum := hCount ▸ hp
    rw [mbqcOriginalTerminalSend,dif_pos hp,mbqcOriginalTerminalSend,dif_pos hq]
    let rows := mbqcOriginalRosterGeometryRows h
    let a := mbqcOriginalTerminalSlotEquiv p ⟨k,hp⟩
    let b := mbqcOriginalTerminalSlotEquiv q ⟨k,hq⟩
    have hSlots : (a.1.val,a.2.val) = (b.1.val,b.2.val) :=
      (mbqcOriginalTerminalSlot_eq p hp).symm.trans
        ((congrArg (fun x => mbqcCopyAtRound x k) hSizes).trans (mbqcOriginalTerminalSlot_eq q hq))
    have hRow : rows a = b := terminalRows_eq_of_val_eq q _ _ (congrArg Prod.fst hSlots) (congrArg Prod.snd hSlots)
    change List.ofFn (MBQCDowngradePorts.correctionBits (τ a)) = List.ofFn (MBQCDowngradePorts.correctionBits (τ (rows.symm b)))
    rw [← hRow,rows.symm_apply_apply]
  · rw [mbqcOriginalTerminalSend,dif_neg hp,mbqcOriginalTerminalSend,dif_neg (fun hq => hp (hCount.symm ▸ hq))]

private theorem liveVertex_cast_row {a b c d : ℕ} {left right : List BrickworkEdge}
    (hr : a = b) (hc : c = d) (hl : left = right)
    (ht : MBQCOriginalLiveVertex a c left = MBQCOriginalLiveVertex b d right) (v : MBQCOriginalLiveVertex a c left) :
    (Equiv.cast ht v).val.1.val = v.val.1.val := by
  subst b d right
  rfl

private theorem originalTerminalVertex_row (plans : List MBQCCopyPlan) {k : ℕ} (hTime : mbqcPlanEdgeRounds plans ≤ k)
    (i : Fin plans.length) (hCols : 0 < plans[i].shape.columns) (v : MBQCOriginalRosterVertex plans k i) :
    (mbqcOriginalRosterTerminalVertex plans hTime i hCols v).val = v.val.1.val := by
  unfold mbqcOriginalRosterTerminalVertex
  let edges := brickworkEdges plans[i].shape.rows plans[i].shape.columns
  have hProg : edges.take (mbqcOriginalCopyProgress plans k i) = edges :=
    (congrArg edges.take (mbqcOriginalCopyProgress_terminal plans hTime i)).trans (List.take_length (l := edges))
  exact liveVertex_cast_row rfl rfl hProg _ v

/-- Terminal vertex reindexing keeps the same original copy and row. -/
theorem mbqcOriginalRosterGeometryTerminalVertex {p q : List MBQCCopyPlan} {k : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : mbqcPlanEdgeRounds p ≤ k) (hq : mbqcPlanEdgeRounds q ≤ k)
    (i : Fin p.length) (hpCol : 0 < p[i].shape.columns)
    (hqCol : 0 < q[mbqcOriginalRosterGeometryCopies h i].shape.columns) (u : MBQCOriginalRosterVertex p k i) :
    let j := mbqcOriginalRosterGeometryCopies h i
    let row : Fin p[i].shape.rows ≃ Fin q[j].shape.rows :=
      finCongr (congrArg Prod.fst (mbqcOriginalRosterGeometry_copy_dimensions h i))
    mbqcOriginalRosterTerminalVertex q hq j hqCol (mbqcOriginalRosterGeometryVertex h k i u) =
      row (mbqcOriginalRosterTerminalVertex p hp i hpCol u) := by
  intro j row
  have hd := mbqcOriginalRosterGeometry_copy_dimensions h i
  have hr : p[i].shape.rows = q[j].shape.rows := congrArg Prod.fst hd
  have hc : p[i].shape.columns = q[j].shape.columns := congrArg Prod.snd hd
  have hTime := mbqcOriginalRosterGeometry_copy_progress h k i
  have hEdges : (brickworkEdges p[i].shape.rows p[i].shape.columns).take (mbqcOriginalCopyProgress p k i) =
      (brickworkEdges q[j].shape.rows q[j].shape.columns).take (mbqcOriginalCopyProgress q k j) := by rw [hr,hc,hTime]
  apply Fin.ext
  rw [originalTerminalVertex_row]
  change (mbqcOriginalRosterGeometryVertex h k i u).val.1.val = (mbqcOriginalRosterTerminalVertex p hp i hpCol u).val
  rw [originalTerminalVertex_row]
  exact liveVertex_cast_row hr hc hEdges _ u

/-- Flattening the completed live graph uses exactly the corresponding
last-column vertices, with the carried physical spectator held fixed. -/
theorem mbqcOriginalRosterTerminalFlat_geometry {p q : List MBQCCopyPlan} {k : ℕ} {S : Type*}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : mbqcPlanEdgeRounds p ≤ k) (hq : mbqcPlanEdgeRounds q ≤ k)
    (cp : ∀ i : Fin p.length, 0 < p[i].shape.columns) (cq : ∀ i : Fin q.length, 0 < q[i].shape.columns)
    (x : MBQCOriginalRosterBasis p S k) :
    let rows := mbqcOriginalRosterGeometryRows h
    mbqcOriginalRosterTerminalFlatEquiv q S hq cq (mbqcOriginalRosterGeometryBasis h S k x) =
      ((Equiv.arrowCongr rows (Equiv.refl Bool)).prodCongr (Equiv.refl S)) (mbqcOriginalRosterTerminalFlatEquiv p S hp cp x) := by
  intro rows
  apply Prod.ext
  · funext y
    obtain ⟨⟨i,a⟩,rfl⟩ := rows.surjective y
    let j := mbqcOriginalRosterGeometryCopies h i
    let row : Fin p[i].shape.rows ≃ Fin q[j].shape.rows :=
      finCongr (congrArg Prod.fst (mbqcOriginalRosterGeometry_copy_dimensions h i))
    let E := mbqcOriginalRosterTerminalVertex p hp i (cp i)
    let F := mbqcOriginalRosterTerminalVertex q hq j (cq j)
    have hVertex : mbqcOriginalRosterGeometryVertex h k i (E.symm a) = F.symm (row a) := by
      apply F.injective
      rw [F.apply_symm_apply]
      have hv : F (mbqcOriginalRosterGeometryVertex h k i (E.symm a)) = row (E (E.symm a)) :=
        mbqcOriginalRosterGeometryTerminalVertex h hp hq i (cp i) (cq j) (E.symm a)
      rw [E.apply_symm_apply] at hv
      exact hv
    change (mbqcOriginalRosterGeometryBasis h S k x).1 j (F.symm (row a)) = x.1 i (E.symm a)
    rw [mbqcOriginalRosterGeometryBasis_copy,mbqcOriginalRosterGeometryWord_vertex,← hVertex]
    exact congrArg (x.1 i) ((mbqcOriginalRosterGeometryVertex h k i).symm_apply_apply _)
  · rfl

end

end QSampVerif
