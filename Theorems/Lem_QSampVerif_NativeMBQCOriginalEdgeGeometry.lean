import Theorems.Lem_QSampVerif_NativeMBQCOriginalGeometryFocus

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 12000
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix

noncomputable section

private abbrev CopyWord (p : MBQCCopyPlan) (r : ℕ) :=
  MBQCOriginalLiveVertex p.shape.rows p.shape.columns ((brickworkEdges p.shape.rows p.shape.columns).take r) → Bool

private abbrev Word (plans : List MBQCCopyPlan) (k : ℕ) (i : Fin plans.length) :=
  CopyWord plans[i] (mbqcOriginalCopyProgress plans k i)

universe u

private theorem geometryCast_square {A B C D : Type u}
    (h₁ : A = B) (h₂ : B = D) (h₃ : A = C) (h₄ : C = D) (a : A) :
    Equiv.cast h₂ (Equiv.cast h₁ a) = Equiv.cast h₄ (Equiv.cast h₃ a) := by
  subst B C D
  rfl

private theorem rosterFocus_atCopy {p q : List MBQCCopyPlan} {S : Type*} {k : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (i : Fin p.length) (j : Fin q.length) (hj : mbqcOriginalRosterGeometryCopies h i = j)
    (x : MBQCOriginalRosterBasis p S k) :
    let a := (mbqcOriginalRosterGeometryWord h k i).trans (Equiv.cast (congrArg (Word q k) hj))
    let b := (mbqcOriginalRosterGeometryRest h S k i).trans (Equiv.cast (congrArg (MBQCOriginalRosterRest q S k) hj))
    mbqcOriginalRosterFocus q S k j (mbqcOriginalRosterGeometryBasis h S k x) =
      (a.prodCongr b) (mbqcOriginalRosterFocus p S k i x) := by
  subst j
  intro a b
  exact mbqcOriginalRosterFocus_geometry h i x

/-- The actual preceding graph edge chart has the same active word and
the same carried coordinates across private assignments on a common
public graph geometry. -/
theorem mbqcOriginalRosterEdgeBefore_geometry {p q : List MBQCCopyPlan} {S : Type*} {k : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : k < mbqcPlanEdgeRounds p) (hq : k < mbqcPlanEdgeRounds q) (x : MBQCOriginalRosterBasis p S k) :
    let i := mbqcOriginalEdgeCopy p hp
    let j := mbqcOriginalEdgeCopy q hq
    let ij := mbqcOriginalRosterGeometry_edgeCopy h hp hq
    let a := (mbqcOriginalRosterGeometryWord h k i).trans (Equiv.cast (congrArg (Word q k) ij))
    let b := (mbqcOriginalRosterGeometryRest h S k i).trans (Equiv.cast (congrArg (MBQCOriginalRosterRest q S k) ij))
    let w₁ := Equiv.cast (congrArg (CopyWord p[i]) (mbqcOriginalCopyProgress_current p hp).1)
    let w₂ := Equiv.cast (congrArg (CopyWord q[j]) (mbqcOriginalCopyProgress_current q hq).1)
    let active := (w₁.symm.trans a).trans w₂
    mbqcOriginalRosterEdgeBefore q S hq (mbqcOriginalRosterGeometryBasis h S k x) =
      (active.prodCongr b) (mbqcOriginalRosterEdgeBefore p S hp x) := by
  intro i j ij a b w₁ w₂ active
  change (w₂.prodCongr (Equiv.refl _)) (mbqcOriginalRosterFocus q S k j (mbqcOriginalRosterGeometryBasis h S k x)) =
    (active.prodCongr b) ((w₁.prodCongr (Equiv.refl _)) (mbqcOriginalRosterFocus p S k i x))
  rw [rosterFocus_atCopy h i j ij x]
  let z := mbqcOriginalRosterFocus p S k i x
  apply Prod.ext
  · change w₂ (a z.1) = w₂ (a (w₁.symm (w₁ z.1)))
    rw [Equiv.symm_apply_apply]
  · rfl

/-- Restore idle copy words from the successor frame to the preceding
frame, without changing any word or its carried spectator. -/
def mbqcOriginalRosterIdleCast (plans : List MBQCCopyPlan) (S : Type*) (k : ℕ) (i : Fin plans.length)
    (away : ∀ j : {a : Fin plans.length // a ≠ i}, mbqcOriginalCopyProgress plans (k+1) j.val =
      mbqcOriginalCopyProgress plans k j.val) : MBQCOriginalRosterRest plans S (k+1) i ≃ MBQCOriginalRosterRest plans S k i :=
  (Equiv.piCongrRight (fun j : {a : Fin plans.length // a ≠ i} =>
    Equiv.cast (congrArg (CopyWord plans[j.val]) (away j)))).prodCongr (Equiv.refl S)

/-- The inactive original graph words are transported in the same way
whether the cut is first reindexed or the local clock is first restored. -/
theorem mbqcOriginalRosterGeometryRest_idle {p q : List MBQCCopyPlan} {S : Type*} {k : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (i : Fin p.length)
    (hp : ∀ j : {a : Fin p.length // a ≠ i}, mbqcOriginalCopyProgress p (k+1) j.val = mbqcOriginalCopyProgress p k j.val)
    (hq : ∀ j : {a : Fin q.length // a ≠ mbqcOriginalRosterGeometryCopies h i},
      mbqcOriginalCopyProgress q (k+1) j.val = mbqcOriginalCopyProgress q k j.val)
    (x : MBQCOriginalRosterRest p S (k+1) i) :
    let E := mbqcOriginalRosterGeometryCopies h
    mbqcOriginalRosterIdleCast q S k (E i) hq (mbqcOriginalRosterGeometryRest h S (k+1) i x) =
      mbqcOriginalRosterGeometryRest h S k i (mbqcOriginalRosterIdleCast p S k i hp x) := by
  intro E
  let F := E.subtypeEquiv (p := fun j => j ≠ i) (q := fun j => j ≠ E i) fun _ => E.injective.ne_iff.symm
  let G (k : ℕ) := F.piCongr (W := fun y => Word p k y.val) (Z := fun z => Word q k z.val)
    (fun j => mbqcOriginalRosterGeometryWord h k j.val)
  let P (j : {a : Fin p.length // a ≠ i}) := Equiv.cast (congrArg (CopyWord p[j.val]) (hp j))
  let Q (j : {a : Fin q.length // a ≠ E i}) := Equiv.cast (congrArg (CopyWord q[j.val]) (hq j))
  apply Prod.ext
  · funext j
    obtain ⟨a,rfl⟩ := F.surjective j
    let v (j : {a : Fin p.length // a ≠ i}) := P j (x.1 j)
    change Q (F a) (G (k+1) x.1 (F a)) = G k v (F a)
    have hBefore := F.piCongr_apply_apply (W := fun y => Word p k y.val) (Z := fun z => Word q k z.val)
      (fun j => mbqcOriginalRosterGeometryWord h k j.val) v a
    have hAfter := F.piCongr_apply_apply (W := fun y => Word p (k+1) y.val) (Z := fun z => Word q (k+1) z.val)
      (fun j => mbqcOriginalRosterGeometryWord h (k+1) j.val) x.1 a
    change G k v (F a) = mbqcOriginalRosterGeometryWord h k a.val (P a (x.1 a)) at hBefore
    change G (k+1) x.1 (F a) = mbqcOriginalRosterGeometryWord h (k+1) a.val (x.1 a) at hAfter
    rw [hBefore,hAfter]
    exact geometryCast_square _ _ _ _ (x.1 a)
  · rfl

private theorem geometryRest_idle_atCopy {p q : List MBQCCopyPlan} {S : Type*} {k : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (i : Fin p.length) (j : Fin q.length) (ij : mbqcOriginalRosterGeometryCopies h i = j)
    (hp : ∀ z : {a : Fin p.length // a ≠ i}, mbqcOriginalCopyProgress p (k+1) z.val =
      mbqcOriginalCopyProgress p k z.val)
    (hq : ∀ z : {a : Fin q.length // a ≠ j}, mbqcOriginalCopyProgress q (k+1) z.val =
      mbqcOriginalCopyProgress q k z.val)
    (x : MBQCOriginalRosterRest p S (k+1) i) :
    let b (l : ℕ) := (mbqcOriginalRosterGeometryRest h S l i).trans (Equiv.cast (congrArg (MBQCOriginalRosterRest q S l) ij))
    mbqcOriginalRosterIdleCast q S k j hq (b (k+1) x) = b k (mbqcOriginalRosterIdleCast p S k i hp x) := by
  subst j
  exact mbqcOriginalRosterGeometryRest_idle h i hp hq x

/-- The same public geometry reindexes the original succeeding edge
chart, keeping the preceding inactive copy words unchanged. -/
theorem mbqcOriginalRosterEdgeAfter_geometry {p q : List MBQCCopyPlan} {S : Type*} {k : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : k < mbqcPlanEdgeRounds p) (hq : k < mbqcPlanEdgeRounds q) (x : MBQCOriginalRosterBasis p S (k+1)) :
    let i := mbqcOriginalEdgeCopy p hp
    let j := mbqcOriginalEdgeCopy q hq
    let ij := mbqcOriginalRosterGeometry_edgeCopy h hp hq
    let a := (mbqcOriginalRosterGeometryWord h (k+1) i).trans (Equiv.cast (congrArg (Word q (k+1)) ij))
    let b := (mbqcOriginalRosterGeometryRest h S k i).trans (Equiv.cast (congrArg (MBQCOriginalRosterRest q S k) ij))
    let w₁ := Equiv.cast (congrArg (CopyWord p[i]) (mbqcOriginalCopyProgress_current p hp).2)
    let w₂ := Equiv.cast (congrArg (CopyWord q[j]) (mbqcOriginalCopyProgress_current q hq).2)
    let active := (w₁.symm.trans a).trans w₂
    mbqcOriginalRosterEdgeAfter q S hq (mbqcOriginalRosterGeometryBasis h S (k+1) x) =
      (active.prodCongr b) (mbqcOriginalRosterEdgeAfter p S hp x) := by
  intro i j ij a b w₁ w₂ active
  let pAway (z : {a : Fin p.length // a ≠ i}) := mbqcOriginalCopyProgress_away p hp z.val z.property
  let qAway (z : {a : Fin q.length // a ≠ j}) := mbqcOriginalCopyProgress_away q hq z.val z.property
  let pIdle := mbqcOriginalRosterIdleCast p S k i pAway
  let qIdle := mbqcOriginalRosterIdleCast q S k j qAway
  let bNext := (mbqcOriginalRosterGeometryRest h S (k+1) i).trans
    (Equiv.cast (congrArg (MBQCOriginalRosterRest q S (k+1)) ij))
  change (w₂.prodCongr qIdle) (mbqcOriginalRosterFocus q S (k+1) j (mbqcOriginalRosterGeometryBasis h S (k+1) x)) =
    (active.prodCongr b) ((w₁.prodCongr pIdle) (mbqcOriginalRosterFocus p S (k+1) i x))
  rw [rosterFocus_atCopy h i j ij x]
  let z := mbqcOriginalRosterFocus p S (k+1) i x
  apply Prod.ext
  · change w₂ (a z.1) = w₂ (a (w₁.symm (w₁ z.1)))
    rw [Equiv.symm_apply_apply]
  · change qIdle (bNext z.2) = b (pIdle z.2)
    exact geometryRest_idle_atCopy h i j ij pAway qAway z.2

end

end QSampVerif
