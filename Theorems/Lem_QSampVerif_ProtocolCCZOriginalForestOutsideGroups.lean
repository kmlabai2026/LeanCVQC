import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPlacement
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalFreshProduct
import Theorems.Lem_QSampVerif_CCZNativeOriginalOutsideCoordinates

set_option autoImplicit false
set_option maxHeartbeats 1240000
set_option maxRecDepth 9600
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix

variable {v depth ambient lam : ℕ} {C : TargetCircuit} (R : NativeCCZRun v depth ambient)

private abbrev Roots := Fin (cczRootJobIndices R.jobs).length

abbrev OriginalCCZForestOutside {lam : ℕ} {C : TargetCircuit}
    (member : R.Roots → CCZPublicMembers depth) (j : R.Roots) (node : CCZTreeNode depth) :
    Set (R.OriginalCCZForestSlot lam C) :=
  let past := (R.literalForestNodeEquiv (j,node)).val
  R.originalCCZForestSlots lam C past member \ R.originalCCZForestNodeSlots lam C j node (member j)

private abbrev ForestLiveGroup (member : R.Roots → CCZPublicMembers depth) (j : R.Roots) (node : CCZTreeNode depth) :=
  Σ i : R.Roots, {a : MagicSource depth //
    a ∈ cczLiveSources (R.originalCCZTreePrefix (R.literalForestNodeEquiv (j,node)).val i) ∧
    ∀ r : Fin 3, (.inl (i,a.packet (member i) r) : R.OriginalCCZForestSlot lam C) ∈ R.OriginalCCZForestOutside member j node}

private abbrev ForestAuxGroup (member : R.Roots → CCZPublicMembers depth) (j : R.Roots) (node : CCZTreeNode depth) :=
  Σ i : R.Roots, ({n : CCZTreeNode depth //
      n ∈ R.originalCCZTreeRest (R.literalForestNodeEquiv (j,node)).val i ∧
      ∀ p : CCZNodeAuxPacket,
        (.inl (i,.inr (n,p)) : R.OriginalCCZForestSlot lam C) ∈ R.OriginalCCZForestOutside member j node} ×
    CCZPreparedAuxJob)

/-- The exactly surviving original resource factors over all roots:
live magic triples, later original Four supplies, and unopened target
resources. Whole groups contribute because node inputs consume whole
packets and whole resource groups. -/
abbrev OriginalCCZForestOutsideGroup (member : R.Roots → CCZPublicMembers depth) (j : R.Roots) (node : CCZTreeNode depth) :=
  ((R.ForestLiveGroup (lam := lam) (C := C) member j node) ⊕
    (R.ForestAuxGroup (lam := lam) (C := C) member j node)) ⊕ OriginalTargetFreshGroup lam C

abbrev originalCCZForestOutsideRole {member : R.Roots → CCZPublicMembers depth} {j : R.Roots} {node : CCZTreeNode depth} :
    R.OriginalCCZForestOutsideGroup (lam := lam) (C := C) member j node → Type
  | .inl (.inl _) => Fin 3
  | .inl (.inr a) => Fin a.2.2.kind.logicalWires
  | .inr a => originalTargetFreshRole a

noncomputable instance {member : R.Roots → CCZPublicMembers depth} {j : R.Roots} {node : CCZTreeNode depth} :
    Fintype (R.OriginalCCZForestOutsideGroup (lam := lam) (C := C) member j node) := Fintype.ofFinite _

instance {member : R.Roots → CCZPublicMembers depth} {j : R.Roots} {node : CCZTreeNode depth}
    (g : R.OriginalCCZForestOutsideGroup (lam := lam) (C := C) member j node) :
    Fintype (R.originalCCZForestOutsideRole g) := by
  rcases g with (a|a)|a <;> infer_instance

noncomputable instance {member : R.Roots → CCZPublicMembers depth} {j : R.Roots} {node : CCZTreeNode depth}
    (g : R.OriginalCCZForestOutsideGroup (lam := lam) (C := C) member j node) :
    DecidableEq (R.originalCCZForestOutsideRole g) := by
  rcases g with (a|a)|a <;> infer_instance

def originalCCZForestOutsideGroupSlot {member : R.Roots → CCZPublicMembers depth} {j : R.Roots} {node : CCZTreeNode depth} :
    (Σ g : R.OriginalCCZForestOutsideGroup (lam := lam) (C := C) member j node, R.originalCCZForestOutsideRole g) →
      R.OriginalCCZForestSlot lam C
  | ⟨.inl (.inl ⟨i,a⟩),r⟩ => .inl (i,a.1.packet (member i) r)
  | ⟨.inl (.inr ⟨i,n,a⟩),r⟩ => .inl (i,.inr (n.1,a.nodePacket r))
  | ⟨.inr a,r⟩ => .inr (originalTargetFreshGroupEquiv lam C ⟨a,r⟩)

private theorem originalCCZForestOutsideGroupSlot_mem
    {member : R.Roots → CCZPublicMembers depth} {j : R.Roots} {node : CCZTreeNode depth}
    (a : Σ g : R.OriginalCCZForestOutsideGroup (lam := lam) (C := C) member j node, R.originalCCZForestOutsideRole g) :
    R.originalCCZForestOutsideGroupSlot a ∈ R.OriginalCCZForestOutside member j node := by
  rcases a with ⟨((⟨i,a⟩|⟨i,n,a⟩)|a),r⟩
  · exact a.2.2 r
  · exact n.2.2 (a.nodePacket r)
  · exact ⟨trivial,by rintro ⟨_,_,h⟩; cases h⟩

private theorem originalForestLive_ne_future {member : R.Roots → CCZPublicMembers depth}
    {j i : R.Roots} {node : CCZTreeNode depth}
    (a : {a : MagicSource depth //
      a ∈ cczLiveSources (R.originalCCZTreePrefix (R.literalForestNodeEquiv (j,node)).val i) ∧
      ∀ r : Fin 3, (.inl (i,a.packet (member i) r) : R.OriginalCCZForestSlot lam C) ∈ R.OriginalCCZForestOutside member j node})
    (n : CCZTreeNode depth) (hn : n ∈ R.originalCCZTreeRest (R.literalForestNodeEquiv (j,node)).val i)
    (r : Fin 3) (p : CCZNodeAuxPacket) :
    a.1.packet (member i) r ≠ .inr (n,p) := by
  obtain ⟨(a|a),ha⟩ := a
  · intro h
    cases h
  · intro h
    have he : a = n := congrArg Prod.fst (Sum.inr.inj h)
    exact R.originalCCZTreeRest_disjointPrefix _ i (he ▸ (mem_cczLiveSources.mp ha.1).1) hn

private theorem originalCCZForestOutsideGroupSlot_injective
    {member : R.Roots → CCZPublicMembers depth} {j : R.Roots} {node : CCZTreeNode depth} :
    Function.Injective (R.originalCCZForestOutsideGroupSlot (lam := lam) (C := C) (member := member) (j := j) (node := node)) := by
  rintro ⟨((⟨i,a⟩|⟨i,n,a⟩)|a),r⟩ ⟨((⟨i',b⟩|⟨i',n',b⟩)|b),s⟩ h
  · obtain ⟨hi,ha⟩ := Prod.mk.inj (Sum.inl.inj h)
    subst i'
    have he : (a.1,r) = (b.1,s) := magicSource_packet_pair_injective (member i)
      (show a.1.packet (member i) r = b.1.packet (member i) s from ha)
    have hSub : a = b := Subtype.ext (congrArg Prod.fst he)
    have hrs : r = s := congrArg Prod.snd he
    cases hSub
    cases hrs
    rfl
  · obtain ⟨hi,ha⟩ := Prod.mk.inj (Sum.inl.inj h)
    subst i'
    exact False.elim (R.originalForestLive_ne_future (lam := lam) (C := C) a n'.1 n'.2.1 r (b.nodePacket s) ha)
  · cases h
  · obtain ⟨hi,ha⟩ := Prod.mk.inj (Sum.inl.inj h)
    subst i'
    exact False.elim (R.originalForestLive_ne_future (lam := lam) (C := C) b n.1 n.2.1 s (a.nodePacket r) ha.symm)
  · obtain ⟨hi,ha⟩ := Prod.mk.inj (Sum.inl.inj h)
    subst i'
    obtain ⟨hn,hb⟩ := Prod.mk.inj (Sum.inr.inj ha)
    have hSub : n = n' := Subtype.ext hn
    have he : (⟨a,r⟩ : Σ g : CCZPreparedAuxJob, Fin g.kind.logicalWires) = ⟨b,s⟩ :=
      originalCCZPreparedAuxPacketEquiv.injective hb
    cases hSub
    cases he
    rfl
  · cases h
  · cases h
  · cases h
  · have he : (⟨a,r⟩ : Σ g : OriginalTargetFreshGroup lam C, originalTargetFreshRole g) = ⟨b,s⟩ :=
      (originalTargetFreshGroupEquiv lam C).injective (Sum.inr.inj h)
    cases he
    rfl

private theorem originalCCZForestOutsideGroupSlot_surjective
    {member : R.Roots → CCZPublicMembers depth} {j : R.Roots} {node : CCZTreeNode depth} :
    Function.Surjective (fun a :
      Σ g : R.OriginalCCZForestOutsideGroup (lam := lam) (C := C) member j node, R.originalCCZForestOutsideRole g =>
      (⟨R.originalCCZForestOutsideGroupSlot a,R.originalCCZForestOutsideGroupSlot_mem a⟩ :
        R.OriginalCCZForestOutside (lam := lam) (C := C) member j node)) := by
  let past := (R.literalForestNodeEquiv (j,node)).val
  let scope := R.OriginalCCZForestOutside (lam := lam) (C := C) member j node
  rintro ⟨(⟨i,p⟩|a),hp⟩
  · by_cases hi : i = j
    · subst i
      have hLocal := (R.originalCCZForestOutside_atNode lam C member j node p).1 hp
      rcases hLocal with ⟨a,ha,r,he⟩ | ⟨n,hn,aux,he⟩
      · have hAll (s : Fin 3) : (.inl (j,a.packet (member j) s) : R.OriginalCCZForestSlot lam C) ∈ scope :=
          (R.originalCCZForestOutside_atNode lam C member j node _).2 (Or.inl ⟨a,ha,s,rfl⟩)
        exact ⟨⟨.inl (.inl ⟨j,⟨a,(Finset.mem_sdiff.mp ha).1,hAll⟩⟩),r⟩,
          Subtype.ext (congrArg (fun q => Sum.inl (j,q)) he)⟩
      · let g := originalCCZPreparedAuxPacketEquiv.symm aux
        have hg : g.1.nodePacket g.2 = aux := originalCCZPreparedAuxPacketEquiv.apply_symm_apply aux
        have hTail : n ∈ R.originalCCZTreeRest past j := by
          rw [(R.treeRest_atNode j node).1]
          exact List.mem_cons_of_mem _ hn
        have hAll (a : CCZNodeAuxPacket) : (.inl (j,.inr (n,a)) : R.OriginalCCZForestSlot lam C) ∈ scope :=
          (R.originalCCZForestOutside_atNode lam C member j node _).2 (Or.inr ⟨n,hn,a,rfl⟩)
        exact ⟨⟨.inl (.inr ⟨j,⟨n,hTail,hAll⟩,g.1⟩),g.2⟩,
          Subtype.ext ((congrArg (fun w => Sum.inl (j,Sum.inr (n,w))) hg).trans (congrArg (fun q => Sum.inl (j,q)) he))⟩
    · have hApart (a : CCZTreePacket depth) :
          (.inl (i,a) : R.OriginalCCZForestSlot lam C) ∉ R.originalCCZForestNodeSlots lam C j node (member j) := by
        rintro ⟨b,_,he⟩
        exact hi (congrArg Prod.fst (Sum.inl.inj he))
      have hLocal : p ∈ originalCCZFrontierPackets (member i) (R.originalCCZTreePrefix past i) (R.originalCCZTreeRest past i) :=
        hp.1
      rcases hLocal with ⟨a,ha,r,he⟩ | ⟨n,hn,aux,he⟩
      · have hAll (s : Fin 3) : (.inl (i,a.packet (member i) s) : R.OriginalCCZForestSlot lam C) ∈ scope :=
          ⟨Or.inl ⟨a,ha,s,rfl⟩,hApart _⟩
        exact ⟨⟨.inl (.inl ⟨i,⟨a,ha,hAll⟩⟩),r⟩,Subtype.ext (congrArg (fun q => Sum.inl (i,q)) he)⟩
      · let g := originalCCZPreparedAuxPacketEquiv.symm aux
        have hg : g.1.nodePacket g.2 = aux := originalCCZPreparedAuxPacketEquiv.apply_symm_apply aux
        have hAll (a : CCZNodeAuxPacket) : (.inl (i,.inr (n,a)) : R.OriginalCCZForestSlot lam C) ∈ scope :=
          ⟨Or.inr ⟨n,hn,a,rfl⟩,hApart _⟩
        exact ⟨⟨.inl (.inr ⟨i,⟨n,hn,hAll⟩,g.1⟩),g.2⟩,
          Subtype.ext ((congrArg (fun w => Sum.inl (i,Sum.inr (n,w))) hg).trans (congrArg (fun q => Sum.inl (i,q)) he))⟩
  · let g := (originalTargetFreshGroupEquiv lam C).symm a
    exact ⟨⟨.inr g.1,g.2⟩,Subtype.ext (congrArg Sum.inr ((originalTargetFreshGroupEquiv lam C).apply_symm_apply a))⟩

/-- The exact original outside pad table is the disjoint dependent
product of every surviving physical prepared group's endpoints. -/
noncomputable def originalCCZForestOutsideGroupEquiv
    (member : R.Roots → CCZPublicMembers depth) (j : R.Roots) (node : CCZTreeNode depth) :
    (Σ g : R.OriginalCCZForestOutsideGroup (lam := lam) (C := C) member j node, R.originalCCZForestOutsideRole g) ≃
      R.OriginalCCZForestOutside (lam := lam) (C := C) member j node :=
  Equiv.ofBijective (fun a => ⟨R.originalCCZForestOutsideGroupSlot a,R.originalCCZForestOutsideGroupSlot_mem a⟩)
    ⟨fun _ _ h => R.originalCCZForestOutsideGroupSlot_injective (congrArg Subtype.val h),
      R.originalCCZForestOutsideGroupSlot_surjective⟩

noncomputable abbrev originalCCZForestOutsideCount (member : R.Roots → CCZPublicMembers depth)
    (j : R.Roots) (node : CCZTreeNode depth) : ℕ :=
  let J := R.OriginalCCZForestOutside (lam := lam) (C := C) member j node
  @Fintype.card J (R.originalCCZForestSlotsFintype J)

/-- The placed outside chart and the pure outside product use the
same finite enumeration of the original packet subset. -/
noncomputable def originalCCZForestOutsideGroupIndex (member : R.Roots → CCZPublicMembers depth)
    (j : R.Roots) (node : CCZTreeNode depth) :
    (Σ g : R.OriginalCCZForestOutsideGroup (lam := lam) (C := C) member j node, R.originalCCZForestOutsideRole g) ≃
      Fin (R.originalCCZForestOutsideCount (lam := lam) (C := C) member j node) :=
  (R.originalCCZForestOutsideGroupEquiv (lam := lam) (C := C) member j node).trans
    (R.originalCCZForestSlotsIndex (R.OriginalCCZForestOutside (lam := lam) (C := C) member j node))

noncomputable def originalCCZForestOutsideClearProduct (member : R.Roots → CCZPublicMembers depth)
    (j : R.Roots) (node : CCZTreeNode depth)
    (ψ : (g : R.OriginalCCZForestOutsideGroup (lam := lam) (C := C) member j node) →
      (R.originalCCZForestOutsideRole g → Report v) → ℂ) :
    RegisterBasis v (R.originalCCZForestOutsideCount (lam := lam) (C := C) member j node) → ℂ :=
  fun x => ∏ g, ψ g (fun r => x (R.originalCCZForestOutsideGroupIndex member j node ⟨g,r⟩))

theorem originalCCZForestOutsideClearProduct_weight (member : R.Roots → CCZPublicMembers depth)
    (j : R.Roots) (node : CCZTreeNode depth)
    (ψ : (g : R.OriginalCCZForestOutsideGroup (lam := lam) (C := C) member j node) →
      (R.originalCCZForestOutsideRole g → Report v) → ℂ)
    (hNorm : ∀ g, nativePlainMass (ψ g) = 1) :
    nativePlainMass (R.originalCCZForestOutsideClearProduct member j node ψ) = 1 := by
  let E := (R.originalCCZForestOutsideGroupIndex (lam := lam) (C := C) member j node).symm.arrowCongr (Equiv.refl (Report v))
  let f (x : (Σ g : R.OriginalCCZForestOutsideGroup (lam := lam) (C := C) member j node,
    R.originalCCZForestOutsideRole g) → Report v) := ∏ g, ψ g (fun r => x ⟨g,r⟩)
  calc
    _ = nativePlainMass f := E.sum_comp (fun x => ‖f x‖^2)
    _ = ∏ g, nativePlainMass (ψ g) := originalCCZPacketProduct_weight ψ
    _ = 1 := Finset.prod_eq_one (fun g _ => hNorm g)

theorem originalCCZForestOutsideClearProduct_pad (member : R.Roots → CCZPublicMembers depth)
    (j : R.Roots) (node : CCZTreeNode depth) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v (R.originalCCZForestOutsideCount (lam := lam) (C := C) member j node))
    (ψ : (g : R.OriginalCCZForestOutsideGroup (lam := lam) (C := C) member j node) →
      (R.originalCCZForestOutsideRole g → Report v) → ℂ)
    (x : RegisterBasis v (R.originalCCZForestOutsideCount (lam := lam) (C := C) member j node)) :
    let E := R.originalCCZForestOutsideGroupIndex (lam := lam) (C := C) member j node
    (packetBankPadMatrix π k *ᵥ R.originalCCZForestOutsideClearProduct member j node ψ) x =
      ∏ g, (packetBankPadMatrix π (fun r => k (E ⟨g,r⟩)) *ᵥ ψ g) (fun r => x (E ⟨g,r⟩)) := by
  intro E
  let f := R.originalCCZForestOutsideClearProduct member j node ψ
  have hf : (fun z => f (z ∘ E.symm)) = fun z => ∏ g, ψ g (fun r => z ⟨g,r⟩) := by
    funext z
    unfold f originalCCZForestOutsideClearProduct
    apply Finset.prod_congr rfl
    intro g _
    apply congrArg (ψ g)
    funext r
    exact congrArg z (E.symm_apply_apply ⟨g,r⟩)
  change (packetBankPadMatrix π k *ᵥ f) x = _
  rw [packetBankPadMatrix_at_equiv E π k f x,hf,originalCCZPacketProduct_pad]
  rfl

theorem originalCCZForestOutsideGroupIndex_wire
    (member : R.Roots → CCZPublicMembers depth) (j : R.Roots) (node : CCZTreeNode depth)
    (geom : R.OriginalCCZForestSlot lam C × Fin (3*7^v) ↪ Fin ambient)
    (a : Σ g : R.OriginalCCZForestOutsideGroup (lam := lam) (C := C) member j node, R.originalCCZForestOutsideRole g)
    (u : Fin (3*7^v)) :
    R.originalCCZForestPlaceOn geom (R.OriginalCCZForestOutside member j node)
        (R.originalCCZForestOutsideGroupIndex member j node a,u) =
      geom (R.originalCCZForestOutsideGroupSlot a,u) := by
  let J := R.OriginalCCZForestOutside (lam := lam) (C := C) member j node
  change geom (((R.originalCCZForestSlotsIndex J).symm (R.originalCCZForestOutsideGroupIndex member j node a)).1,u) = _
  rw [originalCCZForestOutsideGroupIndex,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
