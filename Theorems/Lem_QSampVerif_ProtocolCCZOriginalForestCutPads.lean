import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPlacement
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeInputTape

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 8800
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical

variable {v depth ambient lam : ℕ} {C : TargetCircuit} (R : NativeCCZRun v depth ambient)

private abbrev Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev Bank := CCZNodeAuxPacket ⊕ (Fin 14 × Fin 3)

private def originalNodeBankPacket (node : CCZTreeNode depth) (member : CCZPublicMembers depth) :
    Bank → CCZTreePacket depth
  | .inl a => .inr (node,a)
  | .inr (i,r) => node.childPacket member i r

/-- The actual original node bank contains every prepared auxiliary
and every input triple once, in their original physical coordinates. -/
noncomputable def originalCCZForestNodeSlotEquiv (j : R.Roots) (node : CCZTreeNode depth) (member : CCZPublicMembers depth) :
    Bank ≃ R.originalCCZForestNodeSlots lam C j node member :=
  Equiv.ofBijective (fun b => ⟨.inl (j,originalNodeBankPacket node member b),by
    refine ⟨_,?_,rfl⟩
    cases b
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩⟩)
    ⟨by
      rintro (a|⟨i,r⟩) (b|⟨j',s⟩) h
      all_goals have e := congrArg Prod.snd (Sum.inl.inj (congrArg Subtype.val h))
      · exact congrArg Sum.inl (congrArg Prod.snd (Sum.inr.inj e))
      · exact False.elim (node.childPacket_ne_fresh member j' s a e.symm)
      · exact False.elim (node.childPacket_ne_fresh member i r b e)
      · exact congrArg Sum.inr (node.childPacket_injective member e),
    by
      rintro ⟨p,⟨a,(⟨b,he⟩|⟨⟨i,r⟩,he⟩),hp⟩⟩
      · exact ⟨.inl b,Subtype.ext ((congrArg (fun x => Sum.inl (j,x)) he).trans hp.symm)⟩
      · exact ⟨.inr (i,r),Subtype.ext ((congrArg (fun x => Sum.inl (j,x)) he).trans hp.symm)⟩⟩

private noncomputable def subtypeCutEquiv {A : Type*} {W S : Set A} (hWS : W ⊆ S) :
    (W ⊕ (S \ W : Set A)) ≃ S :=
  Equiv.ofBijective (fun
    | .inl a => ⟨a.1,hWS a.2⟩
    | .inr a => ⟨a.1,a.2.1⟩) ⟨by
      rintro (a|a) (b|b) he
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : S => z.1) he))
      · have e : a.1 = b.1 := congrArg (fun z : S => z.1) he
        exact False.elim (b.2.2 (e ▸ a.2))
      · have e : b.1 = a.1 := (congrArg (fun z : S => z.1) he).symm
        exact False.elim (a.2.2 (e ▸ b.2))
      · exact congrArg Sum.inr (Subtype.ext (congrArg (fun z : S => z.1) he)),
    by
      rintro ⟨a,ha⟩
      by_cases h : a ∈ W
      · exact ⟨.inl ⟨a,h⟩,rfl⟩
      · exact ⟨.inr ⟨a,ha,h⟩,rfl⟩⟩

/-- Split the uniform pad tape at the exact full-forest node boundary.
The current opened and unopened keys have the original node tape
equivalence, while every other live packet keeps its own original pad. -/
noncomputable def originalCCZForestCutPadEquiv
    (member : R.Roots → CCZPublicMembers depth) (j : R.Roots) (node : CCZTreeNode depth)
    (tracks : Fin 4 ≃ Bool × Fin 2) :
    let past := (R.literalForestNodeEquiv (j,node)).val
    let S := R.originalCCZForestSlots lam C past member
    let W := R.originalCCZForestNodeSlots lam C j node (member j)
    (S → Pad (Positions v)) ≃
      (OriginalNodeOpenedKeys v × OriginalNodeUnopenedKeys v) × ((S \ W : Set _) → Pad (Positions v)) := by
  intro past S W
  let d : (W ⊕ (S \ W : Set _)) ≃ S := subtypeCutEquiv (R.originalCCZForestSlots_containsNode lam C member j node)
  let bank := R.originalCCZForestNodeSlotEquiv (lam := lam) (C := C) j node (member j)
  let P := Pad (Positions v)
  let localKeys := (Equiv.arrowCongr bank.symm (Equiv.refl P)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ P).trans
      (((Equiv.refl _).prodCongr (Equiv.curry _ _ P)).trans (originalNodeKeyTapeEquiv node (member j) tracks)))
  exact (Equiv.arrowCongr d.symm (Equiv.refl P)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ P).trans (localKeys.prodCongr (Equiv.refl _)))

/-- The pad split reads true original auxiliary and child keys before
the encoder propagation, and leaves outside keys at the same addresses. -/
theorem originalCCZForestCutPadEquiv_apply
    (member : R.Roots → CCZPublicMembers depth) (j : R.Roots) (node : CCZTreeNode depth)
    (tracks : Fin 4 ≃ Bool × Fin 2) :
    let past := (R.literalForestNodeEquiv (j,node)).val
    let S := R.originalCCZForestSlots lam C past member
    let W := R.originalCCZForestNodeSlots lam C j node (member j)
    ∀ pad : S → Pad (Positions v),
      let E := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) member j node tracks
      let nodeKey := (originalNodeKeyTapeEquiv node (member j) tracks).symm (E pad).1
      let hNode := R.originalCCZForestSlots_containsNode lam C member j node
      (∀ a : CCZNodeAuxPacket, nodeKey.1 a = pad ⟨.inl (j,.inr (node,a)),hNode ⟨_,Or.inl ⟨_,rfl⟩,rfl⟩⟩) ∧
      (∀ i : Fin 14, ∀ r : Fin 3, nodeKey.2 i r =
        pad ⟨.inl (j,node.childPacket (member j) i r),hNode ⟨_,Or.inr ⟨(i,r),rfl⟩,rfl⟩⟩) ∧
      (∀ a : (S \ W : Set _), (E pad).2 a = pad ⟨a.1,a.2.1⟩) := by
  intro past S W pad E nodeKey hNode
  have h := (originalNodeKeyTapeEquiv node (member j) tracks).symm_apply_apply
    (fun a => pad ⟨.inl (j,.inr (node,a)),hNode ⟨_,Or.inl ⟨_,rfl⟩,rfl⟩⟩,
     fun i r => pad ⟨.inl (j,node.childPacket (member j) i r),hNode ⟨_,Or.inr ⟨(i,r),rfl⟩,rfl⟩⟩)
  have h' : nodeKey =
      (fun a => pad ⟨.inl (j,.inr (node,a)),hNode ⟨_,Or.inl ⟨_,rfl⟩,rfl⟩⟩,
       fun i r => pad ⟨.inl (j,node.childPacket (member j) i r),hNode ⟨_,Or.inr ⟨(i,r),rfl⟩,rfl⟩⟩) := h
  rw [h']
  exact ⟨fun _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

private noncomputable def originalCCZForestParentSlotEquiv
    (j : R.Roots) (node : CCZTreeNode depth) (member : CCZPublicMembers depth) :
    Fin 3 ≃ R.originalCCZForestParentSlots lam C j node member :=
  Equiv.ofBijective (fun r => ⟨.inl (j,node.retainedPacket member r),⟨r,rfl⟩⟩) ⟨by
    intro a b h
    have he : node.retainedPacket member a = node.retainedPacket member b :=
      congrArg Prod.snd (Sum.inl.inj (congrArg Subtype.val h))
    exact CCZNodeAuxPacket.retained_injective (member node) (congrArg Prod.snd (Sum.inr.inj he)),
    by rintro ⟨p,r,h⟩; exact ⟨r,Subtype.ext h⟩⟩

private theorem forestNext_diff_parent (member : R.Roots → CCZPublicMembers depth)
    (j : R.Roots) (node : CCZTreeNode depth) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let S := R.originalCCZForestSlots lam C k member
    let J := S \ R.originalCCZForestNodeSlots lam C j node (member j)
    let W := R.originalCCZForestParentSlots lam C j node (member j)
    let T := R.originalCCZForestSlots lam C (k+1) member
    W ⊆ T ∧ T \ W = J := by
  intro k S J W T
  have h : T = W ∪ J := R.originalCCZForestSlots_next lam C member j node
  have hApart : Disjoint W J := by
    rw [Set.disjoint_left]
    rintro p ⟨r,rfl⟩ hp
    exact hp.2 ⟨node.retainedPacket (member j) r,Or.inl ⟨_,rfl⟩,rfl⟩
  constructor
  · rw [h]
    exact Set.subset_union_left
  · rw [h]
    ext p
    change ((p ∈ W ∨ p ∈ J) ∧ p ∉ W) ↔ p ∈ J
    constructor
    · rintro ⟨hp|hp,hn⟩
      · exact False.elim (hn hp)
      · exact hp
    · intro hp
      exact ⟨Or.inr hp,fun hw => Set.disjoint_left.mp hApart hw hp⟩

/-- At the next original boundary, the three live parent pads and
the same outside tape are exactly the full surviving uniform pad law. -/
noncomputable def originalCCZForestNextPadEquiv
    (member : R.Roots → CCZPublicMembers depth) (j : R.Roots) (node : CCZTreeNode depth) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let J := R.originalCCZForestSlots lam C k member \ R.originalCCZForestNodeSlots lam C j node (member j)
    let T := R.originalCCZForestSlots lam C (k+1) member
    (T → Pad (Positions v)) ≃ RegisterKeys v 3 × (J → Pad (Positions v)) := by
  intro k J T
  let W := R.originalCCZForestParentSlots lam C j node (member j)
  let hSub := (R.forestNext_diff_parent (lam := lam) (C := C) member j node).1
  let hDiff := (R.forestNext_diff_parent (lam := lam) (C := C) member j node).2
  let d : (W ⊕ (T \ W : Set _)) ≃ T := subtypeCutEquiv hSub
  let outside : (T \ W : Set _) ≃ J := Equiv.setCongr hDiff
  let E := (R.originalCCZForestParentSlotEquiv (lam := lam) (C := C) j node (member j)).sumCongr outside.symm
  exact (Equiv.arrowCongr (E.trans d).symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

theorem originalCCZForestNextPadEquiv_parent
    (member : R.Roots → CCZPublicMembers depth) (j : R.Roots) (node : CCZTreeNode depth)
    (r : Fin 3) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let T := R.originalCCZForestSlots lam C (k+1) member
    let h := (R.forestNext_diff_parent (lam := lam) (C := C) member j node).1
    ∀ pad : T → Pad (Positions v),
      (R.originalCCZForestNextPadEquiv (lam := lam) (C := C) member j node pad).1 r =
        pad ⟨.inl (j,node.retainedPacket (member j) r),h ⟨r,rfl⟩⟩ := by
  intro k T h pad
  rfl

theorem originalCCZForestNextPadEquiv_outside
    (member : R.Roots → CCZPublicMembers depth) (j : R.Roots) (node : CCZTreeNode depth) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let J := R.originalCCZForestSlots lam C k member \ R.originalCCZForestNodeSlots lam C j node (member j)
    let T := R.originalCCZForestSlots lam C (k+1) member
    let h := (R.forestNext_diff_parent (lam := lam) (C := C) member j node).2
    ∀ (pad : T → Pad (Positions v)) (a : J),
      (R.originalCCZForestNextPadEquiv (lam := lam) (C := C) member j node pad).2 a =
        pad ⟨a.1,((Equiv.setCongr h).symm a).2.1⟩ := by
  intro k J T h pad a
  rfl

private theorem forestPad_mean_equiv {Y X A B : Type*} [AddCommMonoid Y] [Module ℂ Y]
    [Fintype X] [Fintype A] [Fintype B] (E : X ≃ A × B) (read : A → B → Y) :
    (Fintype.card X : ℂ)⁻¹ • (∑ x, read (E x).1 (E x).2) =
      (Fintype.card A : ℂ)⁻¹ • ∑ a, (Fintype.card B : ℂ)⁻¹ • ∑ b, read a b := by
  rw [E.sum_comp (fun p => read p.1 p.2),Fintype.card_congr E,Fintype.sum_prod_type,Fintype.card_prod]
  simp only [Nat.cast_mul,mul_inv_rev,mul_comm ((Fintype.card B : ℂ)⁻¹),mul_smul,Finset.smul_sum]

@[instance_reducible]
private noncomputable def forestNodeOpenedUnopenedFintype (v : ℕ) :
    Fintype (OriginalNodeOpenedKeys v × OriginalNodeUnopenedKeys v) :=
  @instFintypeProd _ _ (inferInstanceAs (Fintype (OriginalNodeOpenedKeys v)))
    (inferInstanceAs (Fintype (OriginalNodeUnopenedKeys v)))

@[instance_reducible]
private noncomputable def forestPadFintype (S : Set (R.OriginalCCZForestSlot lam C)) :
    Fintype (S → Pad (Positions v)) :=
  @Pi.instFintype _ _ (Classical.decEq S) (R.originalCCZForestSlotsFintype S) (fun _ => inferInstance)

/-- Uniform original physical keys split independently at the current
node into its opened/unopened keys and the exact surviving outside. -/
theorem originalCCZForestCutPad_average {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    (member : R.Roots → CCZPublicMembers depth) (j : R.Roots) (node : CCZTreeNode depth)
    (tracks : Fin 4 ≃ Bool × Fin 2) :
    let past := (R.literalForestNodeEquiv (j,node)).val
    let S := R.originalCCZForestSlots lam C past member
    let W := R.originalCCZForestNodeSlots lam C j node (member j)
    let J := (S \ W : Set _)
    let E := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) member j node tracks
    letI := R.forestPadFintype S
    letI := R.forestPadFintype J
    letI := forestNodeOpenedUnopenedFintype v
    ∀ read : (OriginalNodeOpenedKeys v × OriginalNodeUnopenedKeys v) → (J → Pad (Positions v)) → Y,
      (Fintype.card (S → Pad (Positions v)) : ℂ)⁻¹ • (∑ p, read (E p).1 (E p).2) =
        (Fintype.card (OriginalNodeOpenedKeys v × OriginalNodeUnopenedKeys v) : ℂ)⁻¹ •
          ∑ k, (Fintype.card (J → Pad (Positions v)) : ℂ)⁻¹ • ∑ a, read k a := by
  intro past S W J E read
  exact @forestPad_mean_equiv Y _ _ _ _ _ (R.forestPadFintype S)
    (forestNodeOpenedUnopenedFintype v) (R.forestPadFintype J) E read

/-- Uniform retained parent keys and the untouched outside tape give
the exact uniform live-pad law at the next original forest boundary. -/
theorem originalCCZForestNextPad_average {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    (member : R.Roots → CCZPublicMembers depth) (j : R.Roots) (node : CCZTreeNode depth) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let J := R.originalCCZForestSlots lam C k member \ R.originalCCZForestNodeSlots lam C j node (member j)
    let T := R.originalCCZForestSlots lam C (k+1) member
    let E := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) member j node
    letI := R.forestPadFintype T
    letI := R.forestPadFintype J
    ∀ read : RegisterKeys v 3 → (J → Pad (Positions v)) → Y,
      (Fintype.card (T → Pad (Positions v)) : ℂ)⁻¹ • (∑ p, read (E p).1 (E p).2) =
        (Fintype.card (RegisterKeys v 3) : ℂ)⁻¹ •
          ∑ l, (Fintype.card (J → Pad (Positions v)) : ℂ)⁻¹ • ∑ a, read l a := by
  intro k J T E read
  exact @forestPad_mean_equiv Y _ _ _ _ _ (R.forestPadFintype T) inferInstance (R.forestPadFintype J) E read

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
