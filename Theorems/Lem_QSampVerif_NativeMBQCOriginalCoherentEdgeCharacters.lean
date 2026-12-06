import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentEdgeCharts
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCharacterGeometry

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 13200

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

noncomputable section

private abbrev V (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)
private abbrev C (plans : List MBQCCopyPlan) {k : ℕ} (h : k < mbqcPlanEdgeRounds plans) := mbqcOriginalEdgeCopy plans h
private abbrev clock (plans : List MBQCCopyPlan) (k : ℕ) := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2

private theorem originalRosterFocusCharacters_atCopy {p q : List MBQCCopyPlan} {k ref a b : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (i : Fin p.length) (j : Fin q.length)
    (hj : mbqcOriginalRosterGeometryCopies h i = j) (hDim : p[i].dimensions = q[j].dimensions) (hClock : a = b)
    (hp : mbqcOriginalCopyProgress p k i = a) (hq : mbqcOriginalCopyProgress q k j = b)
    (pAway : ∀ z : {z : Fin p.length // z ≠ i}, mbqcOriginalCopyProgress p k z.val = mbqcOriginalCopyProgress p ref z.val)
    (qAway : ∀ z : {z : Fin q.length // z ≠ j}, mbqcOriginalCopyProgress q k z.val = mbqcOriginalCopyProgress q ref z.val)
    (f : MBQCOriginalRosterCharacters p k) :
    let E := mbqcOriginalRosterGeometryCopies h
    let active := mbqcOriginalCopyLiveGeometry (congrArg Prod.fst hDim) (congrArg Prod.snd hDim) hClock
    let before := mbqcOriginalRosterFocusCharacters p i hp pAway f
    let after := mbqcOriginalRosterFocusCharacters q j hq qAway (mbqcOriginalRosterGeometryCharacters h k f)
    after.1 = before.1 ∘ active.symm ∧
    ∀ l : {z : Fin p.length // z ≠ i},
      let r : {z : Fin q.length // z ≠ j} := ⟨E l.val,fun x => l.property (E.injective (x.trans hj.symm))⟩
      after.2 r = before.2 l ∘ (mbqcOriginalRosterGeometryVertex h ref l.val).symm := by
  subst j
  intro E active before after
  exact ⟨mbqcOriginalRosterFocusCharacters_geometry h i hp hq pAway qAway f,
    mbqcOriginalRosterFocusCharacters_geometry_idle h i hp hq pAway qAway f⟩

/-- The active character entering a physical edge traverses the same
public live-vertex coordinates as the actual ciphertext. -/
theorem mbqcOriginalRosterEdgeCharactersBefore_publicGeometry {p q : List MBQCCopyPlan} {k : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : k < mbqcPlanEdgeRounds p) (hq : k < mbqcPlanEdgeRounds q) (f : MBQCOriginalRosterCharacters p k) :
    let dims := mbqcOriginalRosterEdgeDimensions_geometry h hp hq
    let active := mbqcOriginalCopyLiveGeometry (congrArg Prod.fst dims) (congrArg Prod.snd dims)
      (mbqcOriginalRosterEdgeClock_geometry h (k := k))
    (mbqcOriginalRosterEdgeCharactersBefore p hp f).1 =
      (mbqcOriginalRosterEdgeCharactersBefore q hq (mbqcOriginalRosterGeometryCharacters h k f)).1 ∘ active := by
  intro dims active
  have hFocus := (originalRosterFocusCharacters_atCopy h (C p hp) (C q hq) (mbqcOriginalRosterGeometry_edgeCopy h hp hq)
    dims (mbqcOriginalRosterEdgeClock_geometry h) (mbqcOriginalCopyProgress_current p hp).1
    (mbqcOriginalCopyProgress_current q hq).1 (fun _ => rfl) (fun _ => rfl) f).1
  change (mbqcOriginalRosterEdgeCharactersBefore q hq (mbqcOriginalRosterGeometryCharacters h k f)).1 =
    (mbqcOriginalRosterEdgeCharactersBefore p hp f).1 ∘ active.symm at hFocus
  rw [hFocus]
  funext x
  exact congrArg (mbqcOriginalRosterEdgeCharactersBefore p hp f).1 (active.symm_apply_apply x).symm

/-- Restore the two copies to their physical rosters after one original
edge. All idle characters and the newly updated active character use
the same public vertex correspondence. -/
theorem mbqcOriginalRosterEdgeCharactersAfter_publicGeometry {p q : List MBQCCopyPlan} {k : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : k < mbqcPlanEdgeRounds p) (hq : k < mbqcPlanEdgeRounds q) (f : MBQCOriginalRosterCharacters p k) :
    let dims := mbqcOriginalRosterEdgeDimensions_geometry h hp hq
    let active := mbqcOriginalCopyLiveGeometry (congrArg Prod.fst dims) (congrArg Prod.snd dims)
      (congrArg Nat.succ (mbqcOriginalRosterEdgeClock_geometry h (k := k)))
    let f' := mbqcOriginalRosterGeometryCharacters h k f
    let P := mbqcOriginalRosterEdgeCharactersBefore p hp f
    let Q := mbqcOriginalRosterEdgeCharactersBefore q hq f'
    let PE := mbqcOriginalRosterEdgeCharactersAfter p hp
    let QE := mbqcOriginalRosterEdgeCharactersAfter q hq
    ∀ (localP : V p[C p hp].shape.rows p[C p hp].shape.columns (clock p k+1) → MBQCOriginalKeyCharacter)
      (localQ : V q[C q hq].shape.rows q[C q hq].shape.columns (clock q k+1) → MBQCOriginalKeyCharacter),
    localP = localQ ∘ active →
    mbqcOriginalRosterGeometryCharacters h (k+1) (PE.symm (localP,P.2)) = QE.symm (localQ,Q.2) := by
  intro dims active f' P Q PE QE localP localQ hLocal
  let i := C p hp
  let j := C q hq
  let E := mbqcOriginalRosterGeometryCopies h
  have hCopy : E i = j := mbqcOriginalRosterGeometry_edgeCopy h hp hq
  let update := PE.symm (localP,P.2)
  let update' := mbqcOriginalRosterGeometryCharacters h (k+1) update
  let pAway (a : {a : Fin p.length // a ≠ i}) := mbqcOriginalCopyProgress_away p hp a.val a.property
  let qAway (a : {a : Fin q.length // a ≠ j}) := mbqcOriginalCopyProgress_away q hq a.val a.property
  have hAfter := originalRosterFocusCharacters_atCopy h i j hCopy dims
    (congrArg Nat.succ (mbqcOriginalRosterEdgeClock_geometry h (k := k))) (mbqcOriginalCopyProgress_current p hp).2
    (mbqcOriginalCopyProgress_current q hq).2 pAway qAway update
  have hBefore := originalRosterFocusCharacters_atCopy h i j hCopy dims
    (mbqcOriginalRosterEdgeClock_geometry h (k := k)) (mbqcOriginalCopyProgress_current p hp).1
    (mbqcOriginalCopyProgress_current q hq).1 (fun _ => rfl) (fun _ => rfl) f
  have hUpdate : PE update = (localP,P.2) := PE.apply_symm_apply _
  apply QE.injective
  rw [QE.apply_symm_apply]
  apply Prod.ext
  · have he : (QE update').1 = (PE update).1 ∘ active.symm := hAfter.1
    rw [he,hUpdate]
    dsimp only
    rw [hLocal]
    funext x
    exact congrArg localQ (active.apply_symm_apply x)
  · let idle (l : {a : Fin p.length // a ≠ i}) : {a : Fin q.length // a ≠ j} :=
      ⟨E l.val,fun hh => l.property (E.injective (hh.trans hCopy.symm))⟩
    have hIdle : Function.Surjective idle := by
      intro j'
      obtain ⟨i',hI⟩ := E.surjective j'.val
      have hi' : i' ≠ i := by
        intro hi'
        subst i'
        exact j'.property (hI.symm.trans hCopy)
      exact ⟨⟨i',hi'⟩,Subtype.ext hI⟩
    funext j'
    obtain ⟨l,rfl⟩ := hIdle j'
    have ha : (QE update').2 (idle l) = (PE update).2 l ∘ (mbqcOriginalRosterGeometryVertex h k l.val).symm := hAfter.2 l
    have hb : Q.2 (idle l) = P.2 l ∘ (mbqcOriginalRosterGeometryVertex h k l.val).symm := hBefore.2 l
    rw [hUpdate] at ha
    exact ha.trans hb.symm

end

end QSampVerif
