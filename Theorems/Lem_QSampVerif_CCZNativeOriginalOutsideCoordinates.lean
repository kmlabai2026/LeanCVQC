import Theorems.Lem_QSampVerif_CCZNativeOriginalFrontierWireChart
import Theorems.Lem_QSampVerif_CCZNativeOriginalPreparedPacketProduct

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix

/-- Outside the current original node bank, the prepared factors are
the live magic origins and the original auxiliary jobs of later nodes. -/
abbrev OriginalCCZOutsideGroup {depth : ℕ} (done future : List (CCZTreeNode depth)) (node : CCZTreeNode depth) :=
  {s : MagicSource depth // s ∈ cczLiveSources done \ node.childSources} ⊕
    ({p : CCZTreeNode depth // p ∈ future} × CCZPreparedAuxJob)

def originalCCZOutsideGroupWidth {depth : ℕ} {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth} :
    OriginalCCZOutsideGroup done future node → ℕ
  | .inl _ => 3
  | .inr a => a.2.kind.logicalWires

def originalCCZOutsideGroupPacket {depth : ℕ} {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (member : CCZPublicMembers depth) :
    (Σ g : OriginalCCZOutsideGroup done future node, Fin (originalCCZOutsideGroupWidth g)) → CCZTreePacket depth
  | ⟨.inl a,r⟩ => a.1.packet member r
  | ⟨.inr (a,j),r⟩ => .inr (a.1,j.nodePacket r)

private theorem originalCCZOutsideGroupPacket_mem {depth : ℕ} (member : CCZPublicMembers depth)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (a : Σ g : OriginalCCZOutsideGroup done future node, Fin (originalCCZOutsideGroupWidth g)) :
    originalCCZOutsideGroupPacket member a ∈ originalCCZOutsidePackets member done future node := by
  rcases a with ⟨(a|⟨a,j⟩),r⟩
  · exact Or.inl ⟨a.1,a.2,r,rfl⟩
  · exact Or.inr ⟨a.1,a.2,j.nodePacket r,rfl⟩

private theorem magicSource_packet_pair_injective {depth : ℕ} (member : CCZPublicMembers depth) :
    Function.Injective (fun a : MagicSource depth × Fin 3 => a.1.packet member a.2) := by
  rintro ⟨(a|a),r⟩ ⟨(b|b),s⟩ h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj h)
    rfl
  · cases h
  · cases h
  · obtain ⟨rfl,he⟩ := Prod.mk.inj (Sum.inr.inj h)
    have h' := CCZNodeAuxPacket.retained_injective (member a) he
    cases h'
    rfl

private theorem originalCCZOutsideGroupPacket_injective {depth : ℕ} (member : CCZPublicMembers depth)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future) :
    Function.Injective
      (originalCCZOutsideGroupPacket (done := done) (future := future) (node := node) member) := by
  have hSep (a b : CCZTreeNode depth) (ha : a ∈ done) (hb : b ∈ future) : a ≠ b :=
    (List.pairwise_append.mp (hOrder ▸ cczTreeNodeOrder_pairwise)).2.2 a ha b (List.mem_cons_of_mem _ hb) |>.1
  have hCross (a : {s : MagicSource depth // s ∈ cczLiveSources done \ node.childSources})
      (b : {p : CCZTreeNode depth // p ∈ future}) (r : Fin 3) (u : CCZNodeAuxPacket) :
      a.1.packet member r ≠ .inr (b.1,u) := by
    obtain ⟨(a|a),ha⟩ := a
    · intro h
      cases h
    · intro h
      exact hSep a b (mem_cczLiveSources.mp (Finset.mem_sdiff.mp ha).1).1 b.2
        (congrArg Prod.fst (Sum.inr.inj h))
  rintro ⟨(a|⟨a,i⟩),r⟩ ⟨(b|⟨b,j⟩),s⟩ h
  · have hh : (a.1,r) = (b.1,s) := magicSource_packet_pair_injective member
      (show a.1.packet member r = b.1.packet member s from h)
    have hab : a = b := Subtype.ext (congrArg Prod.fst hh)
    have hrs : r = s := congrArg Prod.snd hh
    cases hab
    cases hrs
    rfl
  · exact False.elim (hCross a b r (j.nodePacket s) h)
  · exact False.elim (hCross b a s (i.nodePacket r) h.symm)
  · obtain ⟨hab,hij⟩ := Prod.mk.inj (Sum.inr.inj h)
    have hPair : (⟨i,r⟩ : Σ j : CCZPreparedAuxJob, Fin j.kind.logicalWires) = ⟨j,s⟩ :=
      originalCCZPreparedAuxPacketEquiv.injective hij
    have hSub : a = b := Subtype.ext hab
    cases hSub
    cases hPair
    rfl

/-- Reindex every still-live packet of the exact outside chart by its
original resource factor and its within-resource endpoint. -/
noncomputable def originalCCZOutsidePacketEquiv {depth : ℕ} (member : CCZPublicMembers depth)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future) :
    (Σ g : OriginalCCZOutsideGroup done future node, Fin (originalCCZOutsideGroupWidth g)) ≃
      originalCCZOutsidePackets member done future node :=
  Equiv.ofBijective (fun a => ⟨originalCCZOutsideGroupPacket member a,originalCCZOutsideGroupPacket_mem member a⟩)
    ⟨fun _ _ h => originalCCZOutsideGroupPacket_injective member hOrder (congrArg Subtype.val h), by
      rintro ⟨p,(⟨a,ha,r,hr⟩|⟨n,hn,u,hu⟩)⟩
      · exact ⟨⟨.inl ⟨a,ha⟩,r⟩,Subtype.ext hr⟩
      · let a := originalCCZPreparedAuxPacketEquiv.symm u
        have hAux : a.1.nodePacket a.2 = u := originalCCZPreparedAuxPacketEquiv.apply_symm_apply u
        exact ⟨⟨.inr (⟨n,hn⟩,a.1),a.2⟩,Subtype.ext ((congrArg (fun x => Sum.inr (n,x)) hAux).trans hu)⟩⟩

noncomputable def originalCCZOutsidePacketIndex {depth : ℕ} (member : CCZPublicMembers depth)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future) :=
  (originalCCZOutsidePacketEquiv member hOrder).trans (Fintype.equivFin (originalCCZOutsidePackets member done future node))

/-- The product of the clear outside groups in the original outside
packet order. Each group may itself be an arbitrary joint column. -/
noncomputable def originalCCZOutsideBareProduct {v depth : ℕ} (member : CCZPublicMembers depth)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (ψ : (g : OriginalCCZOutsideGroup done future node) →
      RegisterBasis v (originalCCZOutsideGroupWidth g) → ℂ) :
    RegisterBasis v (Fintype.card (originalCCZOutsidePackets member done future node)) → ℂ :=
  fun x => ∏ g, ψ g (fun r => x (originalCCZOutsidePacketIndex member hOrder ⟨g,r⟩))

theorem originalCCZOutsideBareProduct_weight {v depth : ℕ} (member : CCZPublicMembers depth)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (ψ : (g : OriginalCCZOutsideGroup done future node) →
      RegisterBasis v (originalCCZOutsideGroupWidth g) → ℂ)
    (hNorm : ∀ g, nativePlainMass (ψ g) = 1) :
    nativePlainMass (originalCCZOutsideBareProduct member hOrder ψ) = 1 := by
  let E := (originalCCZOutsidePacketIndex member hOrder).symm.arrowCongr (Equiv.refl (Report v))
  let f (x : (Σ g : OriginalCCZOutsideGroup done future node, Fin (originalCCZOutsideGroupWidth g)) → Report v) :=
    ∏ g, ψ g (fun r => x ⟨g,r⟩)
  calc
    _ = nativePlainMass f := E.sum_comp (fun x => ‖f x‖ ^ 2)
    _ = ∏ g, nativePlainMass (ψ g) := originalCCZPacketProduct_weight ψ
    _ = 1 := Finset.prod_eq_one (fun g _ => hNorm g)

/-- The uniform original outside pad table acts on exactly the same
variable-width factors as the original physical frontier. -/
theorem originalCCZOutsideBareProduct_pad {v depth : ℕ} (member : CCZPublicMembers depth)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v (Fintype.card (originalCCZOutsidePackets member done future node)))
    (ψ : (g : OriginalCCZOutsideGroup done future node) →
      RegisterBasis v (originalCCZOutsideGroupWidth g) → ℂ)
    (x : RegisterBasis v (Fintype.card (originalCCZOutsidePackets member done future node))) :
    let E := originalCCZOutsidePacketIndex member hOrder
    (packetBankPadMatrix π k *ᵥ originalCCZOutsideBareProduct member hOrder ψ) x =
      ∏ g, (packetBankPadMatrix π (fun r => k (E ⟨g,r⟩)) *ᵥ ψ g) (fun r => x (E ⟨g,r⟩)) := by
  intro E
  let f := originalCCZOutsideBareProduct member hOrder ψ
  have hf : (fun z => f (z ∘ E.symm)) = fun z => ∏ g, ψ g (fun r => z ⟨g,r⟩) := by
    funext z
    unfold f originalCCZOutsideBareProduct
    apply Finset.prod_congr rfl
    intro g _
    apply congrArg (ψ g)
    funext r
    exact congrArg z (E.symm_apply_apply ⟨g,r⟩)
  change (packetBankPadMatrix π k *ᵥ f) x = _
  rw [packetBankPadMatrix_at_equiv E π k f x,hf,originalCCZPacketProduct_pad]
  rfl

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)

theorem originalCCZOutsidePacketIndex_wire (member : CCZPublicMembers depth)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (a : Σ g : OriginalCCZOutsideGroup done future node, Fin (originalCCZOutsideGroupWidth g))
    (u : Fin (3*7^v)) :
    P.originalCCZPacketPlace (originalCCZOutsidePackets member done future node)
        (originalCCZOutsidePacketIndex member hOrder a,u) =
      P.place (originalCCZOutsideGroupPacket member a,u) := by
  change P.place (((Fintype.equivFin (originalCCZOutsidePackets member done future node)).symm
    (originalCCZOutsidePacketIndex member hOrder a)).1,u) = _
  rw [originalCCZOutsidePacketIndex,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

/-- The outside word of the original ambient workspace reads each
prepared group at its actual physical packet address. -/
theorem originalCCZOutsidePacketIndex_report (member : CCZPublicMembers depth)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future) (x : Qubits ambient)
    (a : Σ g : OriginalCCZOutsideGroup done future node, Fin (originalCCZOutsideGroupWidth g)) :
    (ambientPacketBasis (P.originalCCZPacketPlace (originalCCZOutsidePackets member done future node)) x).1
        (originalCCZOutsidePacketIndex member hOrder a) =
      P.decoderPacketReport x (originalCCZOutsideGroupPacket member a) := by
  funext p
  rw [ambientPacketBasis_used,P.originalCCZOutsidePacketIndex_wire]
  rfl

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
