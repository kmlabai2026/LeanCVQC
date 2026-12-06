import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourcePrefix
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCharacterGeometry

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 12200
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HNTest HNTest.NativeLabel
open scoped Classical

private abbrev Vertex (r c t : ℕ) := MBQCOriginalLiveVertex r c ((brickworkEdges r c).take t)

private theorem liveGeometry_coords {r c t r' c' t' : ℕ}
    (hr : r = r') (hc : c = c') (ht : t = t') (h : Vertex r c t = Vertex r' c' t')
    (v : Vertex r c t) :
    (Equiv.cast h v).val.1.val = v.val.1.val ∧ (Equiv.cast h v).val.2.val = v.val.2.val := by
  subst r' c' t'
  exact ⟨rfl,rfl⟩

/-- Transporting an original live vertex preserves its row and column. -/
theorem mbqcOriginalRosterGeometryVertex_coordinates {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (k : ℕ)
    (i : Fin p.length) (v : MBQCOriginalRosterVertex p k i) :
    let w := mbqcOriginalRosterGeometryVertex h k i v
    w.val.1.val = v.val.1.val ∧ w.val.2.val = v.val.2.val := by
  intro w
  have hDimensions := mbqcOriginalRosterGeometry_copy_dimensions h i
  unfold w mbqcOriginalRosterGeometryVertex
  exact liveGeometry_coords (congrArg Prod.fst hDimensions) (congrArg Prod.snd hDimensions)
    (mbqcOriginalRosterGeometry_copy_progress h k i) _ v

/-- A public geometry change leaves each original retained source
address fixed at the initial graph cut. -/
theorem mbqcOriginalRosterVertexOrder_geometry {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (i : Fin p.length) (v : MBQCOriginalRosterVertex p 0 i) :
    mbqcOriginalRosterVertexOrder q ⟨mbqcOriginalRosterGeometryCopies h i, mbqcOriginalRosterGeometryVertex h 0 i v⟩ =
      finCongr (congrArg mbqcVertexCount h) (mbqcOriginalRosterVertexOrder p ⟨i,v⟩) := by
  let j := mbqcOriginalRosterGeometryCopies h i
  let w := mbqcOriginalRosterGeometryVertex h 0 i v
  have hDims := mbqcOriginalRosterGeometry_copy_dimensions h i
  have hRows : p[i].shape.rows = q[j].shape.rows := congrArg Prod.fst hDims
  have hCoords : w.val.1.val = v.val.1.val ∧ w.val.2.val = v.val.2.val := by
    exact mbqcOriginalRosterGeometryVertex_coordinates h 0 i v
  have hTake : mbqcPlanVertices (p.take i.val) = mbqcPlanVertices (q.take j.val) := by
    have hj : j.val = i.val := rfl
    simp only [mbqcPlanVertices,List.map_take,hj,h]
  have hP := congrArg Fin.val (mbqcOriginalRosterVertexOrder_slot p le_rfl i v)
  have hQ := congrArg Fin.val (mbqcOriginalRosterVertexOrder_slot q le_rfl j w)
  apply Fin.ext
  change (mbqcOriginalRosterVertexOrder q ⟨j,w⟩).val = (mbqcOriginalRosterVertexOrder p ⟨i,v⟩).val
  change (mbqcOriginalRosterVertexOrder p ⟨i,v⟩).val = mbqcPlanVertices (p.take i.val)+v.val.2.val*p[i].shape.rows+v.val.1.val at hP
  change (mbqcOriginalRosterVertexOrder q ⟨j,w⟩).val = mbqcPlanVertices (q.take j.val)+w.val.2.val*q[j].shape.rows+w.val.1.val at hQ
  exact hQ.trans ((congrArg₂ (·+·)
    (congrArg₂ (·+·) hTake.symm (congrArg₂ (·*·) hCoords.2 hRows.symm)) hCoords.1).trans hP.symm)

/-- The original initial graph word in the flattened source chart
has the same bit at every physical retained column across rosters. -/
theorem mbqcOriginalRosterInputEquiv_geometry {p q : List MBQCCopyPlan} {S : Type*}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (x : MBQCOriginalRosterBasis p S 0) :
    let T := Equiv.arrowCongr (finCongr (congrArg mbqcVertexCount h)) (Equiv.refl Bool)
    mbqcOriginalRosterInputEquiv q S (mbqcOriginalRosterGeometryBasis h S 0 x) =
      (T.prodCongr (Equiv.refl S)) (mbqcOriginalRosterInputEquiv p S x) := by
  intro T
  apply Prod.ext
  · funext k
    let F := finCongr (congrArg mbqcVertexCount h)
    obtain ⟨⟨i,v⟩,hv⟩ := (mbqcOriginalRosterVertexOrder p).surjective (F.symm k)
    let j := mbqcOriginalRosterGeometryCopies h i
    let E := mbqcOriginalRosterGeometryVertex h 0 i
    have hk : mbqcOriginalRosterVertexOrder q ⟨j,E v⟩ = k := by
      exact (mbqcOriginalRosterVertexOrder_geometry h i v).trans
        ((congrArg F hv).trans (F.apply_symm_apply k))
    change (mbqcOriginalRosterInputEquiv q S (mbqcOriginalRosterGeometryBasis h S 0 x)).1 k =
      (mbqcOriginalRosterInputEquiv p S x).1 (F.symm k)
    rw [← hv]
    conv_lhs => rw [← hk]
    rw [mbqcOriginalRosterInputEquiv_live_vertex,mbqcOriginalRosterInputEquiv_live_vertex,
      mbqcOriginalRosterGeometryBasis_copy,mbqcOriginalRosterGeometryWord_vertex]
    change x.1 i (E.symm (E v)) = x.1 i v
    rw [E.symm_apply_apply]
  · rfl

namespace HNTest.NativeLabel

private abbrev Outside (plans : List MBQCCopyPlan) (r : ℕ) (S : Type*) :=
  Qubits (r*r-mbqcPlanVertices plans) × S

private def joinSourcePrefix {r m : ℕ} [NeZero r] (hSize : m ≤ r*r) (S : Type*) :
    Qubits m × (Qubits (r*r-m) × S) ≃ (RSPTagVertex r → Bool) × S :=
  let A := (Equiv.sumArrowEquivProdArrow (Fin m) (Fin (r*r-m)) Bool).symm
  let B := A.trans (Equiv.arrowCongr (nativeSourceGraphPrefixAddresses hSize) (Equiv.refl Bool))
  (Equiv.prodAssoc _ _ _).symm.trans (B.prodCongr (Equiv.refl S))

private theorem joinSourcePrefix_geometry {r m n : ℕ} [NeZero r] {S : Type*}
    (hs : m ≤ r*r) (ht : n ≤ r*r) (h : m = n) (x : Qubits m × (Qubits (r*r-m) × S)) :
    let E := Equiv.arrowCongr (finCongr h) (Equiv.refl Bool)
    let F := Equiv.cast (congrArg (fun j => Qubits (r*r-j) × S) h)
    joinSourcePrefix ht S ((E.prodCongr F) x) = joinSourcePrefix hs S x := by
  subst n
  rfl

/-- Compare the entire initial graph chart, including the unused
computation sites, across two private rosters of one geometry. -/
noncomputable def mbqcOriginalSourceGeometryBasis {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (r : ℕ) (S : Type*) :
    MBQCOriginalRosterBasis p (Outside p r S) 0 ≃ MBQCOriginalRosterBasis q (Outside q r S) 0 :=
  let F := Equiv.cast (congrArg (fun j => Qubits (r*r-j) × S) (congrArg mbqcVertexCount h))
  (mbqcOriginalRosterGeometryBasis h (Outside p r S) 0).trans ((Equiv.refl _).prodCongr F)

/-- The transported initial ciphertext coordinates select exactly the
same original source word and unchanged source workspace. -/
theorem mbqcOriginalSourcePrefixBasis_geometry {p q : List MBQCCopyPlan} {r : ℕ} [NeZero r] {S : Type*}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : mbqcPlanVertices p ≤ r*r) (hq : mbqcPlanVertices q ≤ r*r)
    (x : MBQCOriginalRosterBasis p (Outside p r S) 0) :
    mbqcOriginalSourcePrefixBasis q hq S (mbqcOriginalSourceGeometryBasis h r S x) =
      mbqcOriginalSourcePrefixBasis p hp S x := by
  let F := Equiv.cast (congrArg (fun j => Qubits (r*r-j) × S) (congrArg mbqcVertexCount h))
  let E := Equiv.arrowCongr (finCongr (congrArg mbqcVertexCount h)) (Equiv.refl Bool)
  let y := mbqcOriginalRosterGeometryBasis h (Outside p r S) 0 x
  let raw := mbqcOriginalRosterInputEquiv p (Outside p r S) x
  have hInput : mbqcOriginalRosterInputEquiv q (Outside q r S) (mbqcOriginalSourceGeometryBasis h r S x) =
      (E.prodCongr F) raw := by
    have hChart := mbqcOriginalRosterInputEquiv_geometry h x
    change mbqcOriginalRosterInputEquiv q (Outside p r S) y = (E.prodCongr (Equiv.refl _)) raw at hChart
    have hActive := congrArg Prod.fst hChart
    exact Prod.ext hActive rfl
  change joinSourcePrefix hq S (mbqcOriginalRosterInputEquiv q (Outside q r S) (mbqcOriginalSourceGeometryBasis h r S x)) =
    joinSourcePrefix hp S raw
  rw [hInput]
  exact joinSourcePrefix_geometry hp hq (congrArg mbqcVertexCount h) raw

end HNTest.NativeLabel

end QSampVerif
