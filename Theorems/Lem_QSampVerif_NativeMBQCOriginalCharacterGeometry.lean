import Theorems.Lem_QSampVerif_NativeMBQCOriginalEdgeGeometry
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCharacterFocus

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 11400
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

noncomputable section

universe u

private abbrev Ch := MBQCOriginalKeyCharacter
private abbrev Vertex (p : MBQCCopyPlan) (r : ℕ) :=
  MBQCOriginalLiveVertex p.shape.rows p.shape.columns ((brickworkEdges p.shape.rows p.shape.columns).take r)

private theorem vertex_eq_of_dimensions {p q : MBQCCopyPlan} (hm : p.dimensions = q.dimensions)
    {a b : ℕ} (ht : a = b) : Vertex p a = Vertex q b := by
  have hr : p.shape.rows = q.shape.rows := congrArg Prod.fst hm
  have hc : p.shape.columns = q.shape.columns := congrArg Prod.snd hm
  simp only [Vertex,hr,hc,ht]

/-- The exact surviving physical vertices have the same addresses on
a common public geometry, irrespective of the original private plans. -/
def mbqcOriginalRosterGeometryVertex {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (k : ℕ) (i : Fin p.length) :
    MBQCOriginalRosterVertex p k i ≃ MBQCOriginalRosterVertex q k (mbqcOriginalRosterGeometryCopies h i) :=
  Equiv.cast (vertex_eq_of_dimensions (mbqcOriginalRosterGeometry_copy_dimensions h i)
    (mbqcOriginalRosterGeometry_copy_progress h k i))

private theorem vertexWord_cast {A B X : Type u} (e : A = B) (f : (A → X) = (B → X)) :
    Equiv.cast f = Equiv.arrowCongr (Equiv.cast e) (Equiv.refl X) := by
  subst B
  rfl

/-- The exact live ciphertext word casts are induced by the same
physical original vertex reindexing. -/
theorem mbqcOriginalRosterGeometryWord_vertex {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (k : ℕ) (i : Fin p.length) :
    mbqcOriginalRosterGeometryWord h k i = Equiv.arrowCongr
      (mbqcOriginalRosterGeometryVertex h k i) (Equiv.refl Bool) :=
  vertexWord_cast _ _

/-- Reindex the original source characters on the same physical
vertices as the ciphertext, keeping each Fourier coordinate intact. -/
def mbqcOriginalRosterGeometryCharacters {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (k : ℕ) :
    MBQCOriginalRosterCharacters p k ≃ MBQCOriginalRosterCharacters q k :=
  (mbqcOriginalRosterGeometryCopies h).piCongr
    (fun i => Equiv.arrowCongr (mbqcOriginalRosterGeometryVertex h k i) (Equiv.refl Ch))

theorem mbqcOriginalRosterGeometryCharacters_apply {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (k : ℕ)
    (f : MBQCOriginalRosterCharacters p k) (i : Fin p.length) :
    (mbqcOriginalRosterGeometryCharacters h k f) (mbqcOriginalRosterGeometryCopies h i) =
      f i ∘ (mbqcOriginalRosterGeometryVertex h k i).symm :=
  (mbqcOriginalRosterGeometryCopies h).piCongr_apply_apply
    (W := fun j => MBQCOriginalRosterVertex p k j → Ch) (Z := fun j => MBQCOriginalRosterVertex q k j → Ch)
    (fun i => Equiv.arrowCongr (mbqcOriginalRosterGeometryVertex h k i) (Equiv.refl Ch)) f i

private theorem vertexFocus_square {A B C D X : Type u}
    (h₁ : A = B) (h₂ : B = D) (h₃ : A = C) (h₄ : C = D) (f : A → X) :
    (f ∘ (Equiv.cast h₁).symm) ∘ (Equiv.cast h₂).symm =
      (f ∘ (Equiv.cast h₃).symm) ∘ (Equiv.cast h₄).symm := by
  subst B C D
  rfl

/-- Focusing a publicly addressed graph copy and changing its public
geometry frame preserve the exact same active character table. -/
theorem mbqcOriginalRosterFocusCharacters_geometry {p q : List MBQCCopyPlan} {k ref a b : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (i : Fin p.length)
    (hp : mbqcOriginalCopyProgress p k i = a)
    (hq : mbqcOriginalCopyProgress q k (mbqcOriginalRosterGeometryCopies h i) = b)
    (awayP : ∀ z : {a : Fin p.length // a ≠ i}, mbqcOriginalCopyProgress p k z.val = mbqcOriginalCopyProgress p ref z.val)
    (awayQ : ∀ z : {a : Fin q.length // a ≠ mbqcOriginalRosterGeometryCopies h i},
      mbqcOriginalCopyProgress q k z.val = mbqcOriginalCopyProgress q ref z.val)
    (f : MBQCOriginalRosterCharacters p k) :
    let j := mbqcOriginalRosterGeometryCopies h i
    let e : Vertex p[i] a ≃ Vertex q[j] b := Equiv.cast (vertex_eq_of_dimensions
      (mbqcOriginalRosterGeometry_copy_dimensions h i)
      (hp.symm.trans ((mbqcOriginalRosterGeometry_copy_progress h k i).trans hq)))
    let f' := mbqcOriginalRosterGeometryCharacters h k f
    (mbqcOriginalRosterFocusCharacters q j hq awayQ f').1 =
      (mbqcOriginalRosterFocusCharacters p i hp awayP f).1 ∘ e.symm := by
  intro j e f'
  rw [(mbqcOriginalRosterFocusCharacters_apply j hq awayQ f').1,
    (mbqcOriginalRosterFocusCharacters_apply i hp awayP f).1,
    show f' j = f i ∘ (mbqcOriginalRosterGeometryVertex h k i).symm from mbqcOriginalRosterGeometryCharacters_apply h k f i]
  exact vertexFocus_square _ _ _ _ (f i)

/-- Every inactive original copy retains the same source character
on its corresponding physical vertex of the carried reference. -/
theorem mbqcOriginalRosterFocusCharacters_geometry_idle {p q : List MBQCCopyPlan} {k ref a b : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (i : Fin p.length)
    (hp : mbqcOriginalCopyProgress p k i = a)
    (hq : mbqcOriginalCopyProgress q k (mbqcOriginalRosterGeometryCopies h i) = b)
    (awayP : ∀ z : {a : Fin p.length // a ≠ i}, mbqcOriginalCopyProgress p k z.val = mbqcOriginalCopyProgress p ref z.val)
    (awayQ : ∀ z : {a : Fin q.length // a ≠ mbqcOriginalRosterGeometryCopies h i},
      mbqcOriginalCopyProgress q k z.val = mbqcOriginalCopyProgress q ref z.val)
    (f : MBQCOriginalRosterCharacters p k) (l : {a : Fin p.length // a ≠ i}) :
    let E := mbqcOriginalRosterGeometryCopies h
    let j := E i
    let s : {a : Fin q.length // a ≠ j} := ⟨E l.val,E.injective.ne l.property⟩
    let f' := mbqcOriginalRosterGeometryCharacters h k f
    (mbqcOriginalRosterFocusCharacters q j hq awayQ f').2 s =
      (mbqcOriginalRosterFocusCharacters p i hp awayP f).2 l ∘ (mbqcOriginalRosterGeometryVertex h ref l.val).symm := by
  intro E j s f'
  rw [(mbqcOriginalRosterFocusCharacters_apply j hq awayQ f').2 s,
    (mbqcOriginalRosterFocusCharacters_apply i hp awayP f).2 l,
    show f' s.val = f l.val ∘ (mbqcOriginalRosterGeometryVertex h k l.val).symm from
      mbqcOriginalRosterGeometryCharacters_apply h k f l.val]
  exact vertexFocus_square _ _ _ _ (f l.val)

end

end QSampVerif
