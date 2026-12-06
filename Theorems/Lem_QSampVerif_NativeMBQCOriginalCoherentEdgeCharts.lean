import Theorems.Lem_QSampVerif_NativeMBQCOriginalEdgeGeometry
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyCoherentGeometry

set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 12500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

noncomputable section

private abbrev C (plans : List MBQCCopyPlan) {k : ℕ} (h : k < mbqcPlanEdgeRounds plans) := mbqcOriginalEdgeCopy plans h
private abbrev clock (plans : List MBQCCopyPlan) (k : ℕ) := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2

/-- The active original copy has the same measured brickwork geometry
under the two authenticated rosters. -/
theorem mbqcOriginalRosterEdgeDimensions_geometry {p q : List MBQCCopyPlan} {k : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : k < mbqcPlanEdgeRounds p) (hq : k < mbqcPlanEdgeRounds q) :
    p[C p hp].dimensions = q[C q hq].dimensions :=
  (mbqcOriginalRosterGeometry_copy_dimensions h (C p hp)).trans
    (congrArg (fun j : Fin q.length => q[j].dimensions) (mbqcOriginalRosterGeometry_edgeCopy h hp hq))

/-- The original addressed copy takes the same local step on the two
physical rosters. -/
theorem mbqcOriginalRosterEdgeClock_geometry {p q : List MBQCCopyPlan} {k : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) : clock p k = clock q k :=
  congrArg (fun ds => (mbqcCopyAtRound ds k).2) (mbqcOriginalRoster_geometry_clocks h).1

/-- The same entire idle register is carried through both physical
realizations of an original edge. -/
def mbqcOriginalRosterEdgeRest_geometry {p q : List MBQCCopyPlan} {k : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (S : Type*)
    (hp : k < mbqcPlanEdgeRounds p) (hq : k < mbqcPlanEdgeRounds q) :
    MBQCOriginalRosterRest p S k (C p hp) ≃ MBQCOriginalRosterRest q S k (C q hq) :=
  (mbqcOriginalRosterGeometryRest h S k (C p hp)).trans
    (Equiv.cast (congrArg (MBQCOriginalRosterRest q S k) (mbqcOriginalRosterGeometry_edgeCopy h hp hq)))

universe u

private theorem cast_word_equiv {A B : Type u} {X : Type*} (h : A = B) :
    Equiv.arrowCongr (Equiv.cast h) (Equiv.refl X) = Equiv.cast (congrArg (fun T : Type u => T → X) h) := by
  subst B
  rfl

/-- Before a physical graph edge, the original ciphertext charts commute
with the live-vertex transport and the unchanged carried chart. -/
theorem mbqcOriginalRosterEdgeBefore_publicGeometry {p q : List MBQCCopyPlan} {k : ℕ} {S : Type*}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : k < mbqcPlanEdgeRounds p) (hq : k < mbqcPlanEdgeRounds q) (x : MBQCOriginalRosterBasis p S k) :
    let dims := mbqcOriginalRosterEdgeDimensions_geometry h hp hq
    let active := mbqcOriginalCopyLiveGeometry (congrArg Prod.fst dims) (congrArg Prod.snd dims)
      (mbqcOriginalRosterEdgeClock_geometry h (k := k))
    let rest := mbqcOriginalRosterEdgeRest_geometry h S hp hq
    mbqcOriginalRosterEdgeBefore q S hq (mbqcOriginalRosterGeometryBasis h S k x) =
      ((Equiv.arrowCongr active (Equiv.refl Bool)).prodCongr rest) (mbqcOriginalRosterEdgeBefore p S hp x) := by
  intro dims active rest
  have hx := mbqcOriginalRosterEdgeBefore_geometry h hp hq x
  dsimp only at hx
  simp only [active,rest,mbqcOriginalRosterEdgeRest_geometry,mbqcOriginalRosterGeometryWord,
    ← Equiv.cast_symm,← Equiv.cast_trans,mbqcOriginalCopyLiveGeometry,cast_word_equiv] at hx ⊢
  refine hx.trans ?_
  apply Prod.ext
  · rfl
  · rfl

/-- After the original edge, the physical surviving live ciphertext
chart uses the same active vertex transport with the next local clock. -/
theorem mbqcOriginalRosterEdgeAfter_publicGeometry {p q : List MBQCCopyPlan} {k : ℕ} {S : Type*}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : k < mbqcPlanEdgeRounds p) (hq : k < mbqcPlanEdgeRounds q) (x : MBQCOriginalRosterBasis p S (k+1)) :
    let dims := mbqcOriginalRosterEdgeDimensions_geometry h hp hq
    let active := mbqcOriginalCopyLiveGeometry (congrArg Prod.fst dims) (congrArg Prod.snd dims)
      (congrArg Nat.succ (mbqcOriginalRosterEdgeClock_geometry h (k := k)))
    let rest := mbqcOriginalRosterEdgeRest_geometry h S hp hq
    mbqcOriginalRosterEdgeAfter q S hq (mbqcOriginalRosterGeometryBasis h S (k+1) x) =
      ((Equiv.arrowCongr active (Equiv.refl Bool)).prodCongr rest) (mbqcOriginalRosterEdgeAfter p S hp x) := by
  intro dims active rest
  have hx := mbqcOriginalRosterEdgeAfter_geometry h hp hq x
  dsimp only at hx
  simp only [active,rest,mbqcOriginalRosterEdgeRest_geometry,mbqcOriginalRosterGeometryWord,
    ← Equiv.cast_symm,← Equiv.cast_trans,mbqcOriginalCopyLiveGeometry,cast_word_equiv] at hx ⊢
  refine hx.trans ?_
  apply Prod.ext
  · rfl
  · rfl

end

end QSampVerif
