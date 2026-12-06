import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterGeometry

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 11000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

noncomputable section

private abbrev Word (plans : List MBQCCopyPlan) (k : ℕ) (i : Fin plans.length) :=
  MBQCOriginalRosterVertex plans k i → Bool

/-- Compare the exact copy's live wire word across private choices
with the same graph dimensions and the same public clock. -/
def mbqcOriginalRosterGeometryWord {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (k : ℕ) (i : Fin p.length) :
    Word p k i ≃ Word q k (mbqcOriginalRosterGeometryCopies h i) :=
  let E := mbqcOriginalRosterGeometryCopies h
  let hd := mbqcOriginalRosterGeometry_copy_dimensions h i
  let hr : p[i].shape.rows = q[E i].shape.rows := congrArg Prod.fst hd
  let hc : p[i].shape.columns = q[E i].shape.columns := congrArg Prod.snd hd
  let ht := mbqcOriginalRosterGeometry_copy_progress h k i
  Equiv.cast (by
    change (MBQCOriginalLiveVertex p[i].shape.rows p[i].shape.columns
      ((brickworkEdges p[i].shape.rows p[i].shape.columns).take (mbqcOriginalCopyProgress p k i)) → Bool) =
      (MBQCOriginalLiveVertex q[E i].shape.rows q[E i].shape.columns
        ((brickworkEdges q[E i].shape.rows q[E i].shape.columns).take (mbqcOriginalCopyProgress q k (E i))) → Bool)
    rw [hr,hc,ht])

theorem mbqcOriginalRosterGeometryBasis_copy {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) {S : Type*} {k : ℕ}
    (x : MBQCOriginalRosterBasis p S k) (i : Fin p.length) :
    (mbqcOriginalRosterGeometryBasis h S k x).1 (mbqcOriginalRosterGeometryCopies h i) =
      mbqcOriginalRosterGeometryWord h k i (x.1 i) :=
  (mbqcOriginalRosterGeometryCopies h).piCongr_apply_apply (mbqcOriginalRosterGeometryWord h k) x.1 i

/-- The same coordinates on all unfocused original copies are carried
with the unchanged arbitrary spectator. -/
def mbqcOriginalRosterGeometryRest {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (S : Type*) (k : ℕ) (i : Fin p.length) :
    MBQCOriginalRosterRest p S k i ≃ MBQCOriginalRosterRest q S k (mbqcOriginalRosterGeometryCopies h i) :=
  let E := mbqcOriginalRosterGeometryCopies h
  let F := E.subtypeEquiv (p := fun j => j ≠ i) (q := fun j => j ≠ E i) fun _ => E.injective.ne_iff.symm
  (F.piCongr fun j => mbqcOriginalRosterGeometryWord h k j.val).prodCongr (Equiv.refl S)

/-- Focusing the addressed copy is consistent with the common original
live basis on two private real and test plans with the same dimensions. -/
theorem mbqcOriginalRosterFocus_geometry {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) {S : Type*} {k : ℕ}
    (i : Fin p.length) (x : MBQCOriginalRosterBasis p S k) :
    mbqcOriginalRosterFocus q S k (mbqcOriginalRosterGeometryCopies h i) (mbqcOriginalRosterGeometryBasis h S k x) =
      ((mbqcOriginalRosterGeometryWord h k i).prodCongr (mbqcOriginalRosterGeometryRest h S k i))
        (mbqcOriginalRosterFocus p S k i x) := by
  let E := mbqcOriginalRosterGeometryCopies h
  let F := E.subtypeEquiv (p := fun j => j ≠ i) (q := fun j => j ≠ E i) fun _ => E.injective.ne_iff.symm
  apply Prod.ext
  · exact mbqcOriginalRosterGeometryBasis_copy h x i
  · apply Prod.ext
    · funext j
      obtain ⟨a,rfl⟩ := F.surjective j
      let T (y : {j : Fin p.length // j ≠ i}) : Word p k y.val ≃ Word q k (F y).val :=
        mbqcOriginalRosterGeometryWord h k y.val
      let v (y : {j : Fin p.length // j ≠ i}) : Word p k y.val := x.1 y.val
      let G := F.piCongr (W := fun y => Word p k y.val) (Z := fun z => Word q k z.val) T
      change (mbqcOriginalRosterGeometryBasis h S k x).1 (E a.val) = G v (F a)
      exact (mbqcOriginalRosterGeometryBasis_copy h x a.val).trans
        (F.piCongr_apply_apply (W := fun y => Word p k y.val) (Z := fun z => Word q k z.val) T v a).symm
    · rfl

end

end QSampVerif
