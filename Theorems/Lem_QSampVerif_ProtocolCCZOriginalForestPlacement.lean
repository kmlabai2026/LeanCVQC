import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestSlots
import Theorems.Lem_QSampVerif_CCZNativeOriginalFrontierReferenceNext

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 9500
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
  (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
  (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)

private abbrev Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev Wire (v : ℕ) := Fin (3*7^v)

@[instance_reducible]
noncomputable def originalCCZForestSlotsFintype (S : Set (R.OriginalCCZForestSlot lam C)) : Fintype S := inferInstance

/-- The enumeration used by the placed forest chart for any packet
subset, including when that subset is written as a set difference. -/
noncomputable def originalCCZForestSlotsIndex (S : Set (R.OriginalCCZForestSlot lam C)) :=
  @Fintype.equivFin S (R.originalCCZForestSlotsFintype S)

/-- Every packet of the original forest tape denotes its actual
ambient wire, with the freshly retained target rows on the same chart. -/
noncomputable def originalCCZForestPlace
    (fresh : TargetOriginalFreshPacket lam C × Wire v ↪ Fin ambient)
    (hFresh : ∀ j : R.Roots, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs j).place)) :
    (R.OriginalCCZForestSlot lam C × Wire v) ↪ Fin ambient where
  toFun
    | (.inl (j,a),u) => (R.originalCCZReplayBlock B hJobs j).place (a,u)
    | (.inr a,u) => fresh (a,u)
  inj' := by
    rintro ⟨(⟨j,a⟩|a),u⟩ ⟨(⟨k,b⟩|b),w⟩ h
    · by_cases e : j = k
      · subst k
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((R.originalCCZReplayBlock B hJobs j).place.injective h)
        rfl
      · exact False.elim (Set.disjoint_left.mp (R.originalCCZReplayBlock_disjoint B hJobs hRoster e)
          ⟨(a,u),rfl⟩ ⟨(b,w),h.symm⟩)
    · exact False.elim (Set.disjoint_left.mp (hFresh j) ⟨(b,w),h.symm⟩ ⟨(a,u),rfl⟩)
    · exact False.elim (Set.disjoint_left.mp (hFresh k) ⟨(a,u),rfl⟩ ⟨(b,w),h.symm⟩)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (fresh.injective h)
      rfl

/-- A physical chart on an arbitrary live subset of the original
forest pad table. -/
noncomputable def originalCCZForestPlaceOn
    (geom : R.OriginalCCZForestSlot lam C × Wire v ↪ Fin ambient) (S : Set (R.OriginalCCZForestSlot lam C)) :
    Fin (@Fintype.card S (R.originalCCZForestSlotsFintype S)) × Wire v ↪ Fin ambient :=
  (((R.originalCCZForestSlotsIndex S).symm.toEmbedding.trans (Function.Embedding.subtype S)).prodMap
    (Function.Embedding.refl _)).trans geom

theorem originalCCZForestPlaceOn_range
    (geom : R.OriginalCCZForestSlot lam C × Wire v ↪ Fin ambient) (S : Set (R.OriginalCCZForestSlot lam C)) :
    Set.range (R.originalCCZForestPlaceOn geom S) = {j | ∃ a ∈ S, ∃ u, geom (a,u) = j} := by
  ext j
  constructor
  · rintro ⟨⟨i,u⟩,h⟩
    exact ⟨((R.originalCCZForestSlotsIndex S).symm i).1,((R.originalCCZForestSlotsIndex S).symm i).2,u,h⟩
  · rintro ⟨a,ha,u,h⟩
    let i := R.originalCCZForestSlotsIndex S ⟨a,ha⟩
    refine ⟨(i,u),?_⟩
    change geom (((R.originalCCZForestSlotsIndex S).symm i).1,u) = _
    rw [show (R.originalCCZForestSlotsIndex S).symm i = ⟨a,ha⟩ from (R.originalCCZForestSlotsIndex S).symm_apply_apply _]
    exact h

theorem originalCCZForestPlaceOn_union
    (geom : R.OriginalCCZForestSlot lam C × Wire v ↪ Fin ambient) (S T : Set (R.OriginalCCZForestSlot lam C)) :
    Set.range (R.originalCCZForestPlaceOn geom (S ∪ T)) =
      Set.range (R.originalCCZForestPlaceOn geom S) ∪ Set.range (R.originalCCZForestPlaceOn geom T) := by
  simp only [R.originalCCZForestPlaceOn_range]
  ext p
  constructor
  · rintro ⟨a,(ha|ha),u,he⟩
    · exact Or.inl ⟨a,ha,u,he⟩
    · exact Or.inr ⟨a,ha,u,he⟩
  · rintro (⟨a,ha,u,he⟩|⟨a,ha,u,he⟩)
    · exact ⟨a,Or.inl ha,u,he⟩
    · exact ⟨a,Or.inr ha,u,he⟩

theorem originalCCZForestPlaceOn_disjoint
    (geom : R.OriginalCCZForestSlot lam C × Wire v ↪ Fin ambient) {S T : Set (R.OriginalCCZForestSlot lam C)}
    (h : Disjoint S T) :
    Disjoint (Set.range (R.originalCCZForestPlaceOn geom S)) (Set.range (R.originalCCZForestPlaceOn geom T)) := by
  rw [R.originalCCZForestPlaceOn_range,R.originalCCZForestPlaceOn_range,Set.disjoint_left]
  rintro j ⟨a,ha,u,he⟩ ⟨b,hb,w,hf⟩
  have hSame : a = b := congrArg Prod.fst (geom.injective (he.trans hf.symm))
  subst b
  exact Set.disjoint_left.mp h ha hb

theorem originalCCZForestPlaceOn_node
    (fresh : TargetOriginalFreshPacket lam C × Wire v ↪ Fin ambient)
    (hFresh : ∀ j : R.Roots, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs j).place))
    (j : R.Roots) (node : CCZTreeNode depth) (member : CCZPublicMembers depth) :
    let geom := R.originalCCZForestPlace B hJobs hRoster fresh hFresh
    let P := R.originalCCZReplayBlock B hJobs j
    Set.range (R.originalCCZForestPlaceOn geom (R.originalCCZForestNodeSlots lam C j node member)) =
      Set.range (P.fullBankPlace node member) := by
  intro geom P
  rw [R.originalCCZForestPlaceOn_range,P.fullBankPlace_range]
  ext p
  constructor
  · rintro ⟨a,⟨b,hb,rfl⟩,u,hp⟩
    exact ⟨b,u,hb,hp⟩
  · rintro ⟨a,u,ha,hp⟩
    exact ⟨.inl (j,a),⟨a,ha,rfl⟩,u,hp⟩

/-- The original full-bank cut extends to the entire forest with all
other intervals and all fresh target resource rows in the exterior. -/
theorem originalCCZForestPlaceOn_cut
    (fresh : TargetOriginalFreshPacket lam C × Wire v ↪ Fin ambient)
    (hFresh : ∀ j : R.Roots, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs j).place))
    (member : R.Roots → CCZPublicMembers depth) (j : R.Roots) (node : CCZTreeNode depth) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let geom := R.originalCCZForestPlace B hJobs hRoster fresh hFresh
    let P := R.originalCCZReplayBlock B hJobs j
    let S := R.originalCCZForestSlots lam C k member
    let J := S \ R.originalCCZForestNodeSlots lam C j node (member j)
    let outside := R.originalCCZForestPlaceOn geom J
    let all := R.originalCCZForestPlaceOn geom S
    Disjoint (Set.range (P.fullBankPlace node (member j))) (Set.range outside) ∧
      Set.range all = Set.range (P.fullBankPlace node (member j)) ∪ Set.range outside := by
  intro k geom P S J outside all
  let W := R.originalCCZForestNodeSlots lam C j node (member j)
  have hNode : W ⊆ S := R.originalCCZForestSlots_containsNode lam C member j node
  have hPlace : Set.range (R.originalCCZForestPlaceOn geom W) = Set.range (P.fullBankPlace node (member j)) :=
    R.originalCCZForestPlaceOn_node B hJobs hRoster fresh hFresh j node (member j)
  have hApart : Disjoint W J := by
    rw [Set.disjoint_left]
    exact fun a ha hb => hb.2 ha
  have hCover : S = W ∪ J := by
    ext a
    change a ∈ S ↔ a ∈ W ∨ (a ∈ S ∧ a ∉ W)
    constructor
    · intro hs
      by_cases ha : a ∈ W
      · exact Or.inl ha
      · exact Or.inr ⟨hs,ha⟩
    · rintro (ha|⟨ha,_⟩)
      · exact hNode ha
      · exact ha
  constructor
  · show Disjoint _ (Set.range (R.originalCCZForestPlaceOn geom J))
    rw [← hPlace]
    exact R.originalCCZForestPlaceOn_disjoint geom hApart
  · change Set.range (R.originalCCZForestPlaceOn geom S) = _
    rw [hCover,R.originalCCZForestPlaceOn_union,hPlace]

theorem originalCCZForestPlaceOn_parent
    (fresh : TargetOriginalFreshPacket lam C × Wire v ↪ Fin ambient)
    (hFresh : ∀ j : R.Roots, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs j).place))
    (j : R.Roots) (node : CCZTreeNode depth) (member : CCZPublicMembers depth) :
    let geom := R.originalCCZForestPlace B hJobs hRoster fresh hFresh
    let P := R.originalCCZReplayBlock B hJobs j
    Set.range (R.originalCCZForestPlaceOn geom (R.originalCCZForestParentSlots lam C j node member)) =
      Set.range (P.originalNodeDecoderActivePlace node member) := by
  intro geom P
  rw [R.originalCCZForestPlaceOn_range]
  ext p
  constructor
  · rintro ⟨a,⟨r,rfl⟩,u,hp⟩
    exact ⟨(r,u),(P.originalNodeDecoderActivePlace_at node member r u).trans hp⟩
  · rintro ⟨⟨r,u⟩,hp⟩
    exact ⟨.inl (j,node.retainedPacket member r),⟨r,rfl⟩,u,
      (P.originalNodeDecoderActivePlace_at node member r u).symm.trans hp⟩

/-- The next full forest keeps exactly the retained parent and the
unchanged outside packets. Every original retired word lies outside it. -/
theorem originalCCZForestPlaceOn_next
    (fresh : TargetOriginalFreshPacket lam C × Wire v ↪ Fin ambient)
    (hFresh : ∀ j : R.Roots, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs j).place))
    (member : R.Roots → CCZPublicMembers depth) (j : R.Roots) (node : CCZTreeNode depth) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let geom := R.originalCCZForestPlace B hJobs hRoster fresh hFresh
    let P := R.originalCCZReplayBlock B hJobs j
    let J := R.originalCCZForestSlots lam C k member \ R.originalCCZForestNodeSlots lam C j node (member j)
    let next := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C (k+1) member)
    Set.range next = Set.range (P.originalNodeDecoderActivePlace node (member j)) ∪
      Set.range (R.originalCCZForestPlaceOn geom J) ∧
    (∀ a ∈ node.retiredNodePackets (member j), ∀ u, P.place (a,u) ∉ Set.range next) := by
  intro k geom P J next
  have hParent : Set.range (R.originalCCZForestPlaceOn geom (R.originalCCZForestParentSlots lam C j node (member j))) =
      Set.range (P.originalNodeDecoderActivePlace node (member j)) :=
    R.originalCCZForestPlaceOn_parent B hJobs hRoster fresh hFresh j node (member j)
  have hSlots : R.originalCCZForestSlots lam C (k+1) member =
      R.originalCCZForestParentSlots lam C j node (member j) ∪ J :=
    R.originalCCZForestSlots_next lam C member j node
  constructor
  · change Set.range (R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C (k+1) member)) = _
    rw [hSlots,R.originalCCZForestPlaceOn_union,hParent]
  · intro a ha u
    change geom (.inl (j,a),u) ∉ Set.range (R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C (k+1) member))
    rw [R.originalCCZForestPlaceOn_range,hSlots]
    rintro ⟨b,hb,w,he⟩
    have e : b = .inl (j,a) := congrArg Prod.fst (geom.injective he)
    subst b
    rcases hb with ⟨r,hr⟩|hb
    · exact ha.2 ⟨r,congrArg Prod.snd (Sum.inl.inj hr)⟩
    · exact hb.2 ⟨a,ha.1,rfl⟩

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
