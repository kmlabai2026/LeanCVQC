import Theorems.Lem_QSampVerif_CCZNativeNodeMassChart
import Theorems.Lem_QSampVerif_CCZNativePreparedAuxChart

set_option autoImplicit false
set_option maxRecDepth 12200
set_option maxHeartbeats 3950000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical

noncomputable section

private def sixPacketPair : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv

def nativeNodeFullBankEquiv : NativeNodeFullBank ≃ ((Fin 14 × Fin 3) ⊕ CCZNodeAuxPacket) where
  toFun
    | .inl (i,.inl r) => match sixPacketPair.symm r with
        | .inl r => .inl (i,r)
        | .inr r => .inr (CCZNodeAuxPacket.outer r i)
    | .inl (i,.inr (.inl (g,b))) => .inr (CCZNodeAuxPacket.useH i g b)
    | .inl (i,.inr (.inr (.inl (g,e)))) => .inr (CCZNodeAuxPacket.gadget i g e)
    | .inl (i,.inr (.inr (.inr (g,b)))) => .inr (CCZNodeAuxPacket.lower i g b)
    | .inr f => .inr (nodePostUseFreshPacket f)
  invFun
    | .inl (i,r) => .inl (i,.inl (sixPacketPair (.inl r)))
    | .inr (.inl (r,i)) => .inl (i,.inl (sixPacketPair (.inr r)))
    | .inr (.inr (.inl (r,c))) => .inr (.inl (r,c))
    | .inr (.inr (.inr (.inl (r,c)))) => .inr (.inr (.inl (r,c)))
    | .inr (.inr (.inr (.inr (.inl (j,b))))) => match CCZNodeAuxPacket.hadamardRoster.symm j with
        | .inl (i,g) => .inl (i,.inr (.inl (g,b)))
        | .inr g => .inr (.inr (.inr (g,b)))
    | .inr (.inr (.inr (.inr (.inr (.inl (i,g,e)))))) => .inl (i,.inr (.inr (.inl (g,e))))
    | .inr (.inr (.inr (.inr (.inr (.inr (i,g,b)))))) => .inl (i,.inr (.inr (.inr (g,b))))
  left_inv := by
    rintro (⟨i,r | a⟩ | f)
    · rcases hr : sixPacketPair.symm r with r' | r'
      · have h : sixPacketPair (.inl r') = r := (congrArg sixPacketPair hr).symm.trans (sixPacketPair.apply_symm_apply r)
        subst r
        simp only [Equiv.symm_apply_apply]
      · have h : sixPacketPair (.inr r') = r := (congrArg sixPacketPair hr).symm.trans (sixPacketPair.apply_symm_apply r)
        subst r
        simp only [Equiv.symm_apply_apply]
        rfl
    · rcases a with ⟨g,b⟩ | (⟨g,e⟩ | ⟨g,b⟩)
      · change ((match CCZNodeAuxPacket.hadamardRoster.symm (CCZNodeAuxPacket.hadamardRoster (.inl (i,g))) with
          | .inl (i,g) => .inl (i,.inr (.inl (g,b)))
          | .inr g => .inr (.inr (.inr (g,b)))) : NativeNodeFullBank) = _
        rw [Equiv.symm_apply_apply]
      · rfl
      · rfl
    · rcases f with ⟨r,c⟩ | (⟨r,c⟩ | ⟨g,b⟩)
      · rfl
      · rfl
      · change ((match CCZNodeAuxPacket.hadamardRoster.symm (CCZNodeAuxPacket.hadamardRoster (.inr g)) with
          | .inl (i,g) => .inl (i,.inr (.inl (g,b)))
          | .inr g => .inr (.inr (.inr (g,b)))) : NativeNodeFullBank) = _
        rw [Equiv.symm_apply_apply]
  right_inv := by
    rintro (⟨i,r⟩ | (⟨r,i⟩ | (⟨r,c⟩ | (⟨r,c⟩ | (⟨j,b⟩ | (⟨i,g,e⟩ | ⟨i,g,b⟩))))))
    · change ((match sixPacketPair.symm (sixPacketPair (.inl r)) with
        | .inl r => .inl (i,r)
        | .inr r => .inr (CCZNodeAuxPacket.outer r i)) : (Fin 14 × Fin 3) ⊕ CCZNodeAuxPacket) = _
      rw [Equiv.symm_apply_apply]
    · change ((match sixPacketPair.symm (sixPacketPair (.inr r)) with
        | .inl r => .inl (i,r)
        | .inr r => .inr (CCZNodeAuxPacket.outer r i)) : (Fin 14 × Fin 3) ⊕ CCZNodeAuxPacket) = _
      rw [Equiv.symm_apply_apply]
      rfl
    · rfl
    · rfl
    · rcases h : CCZNodeAuxPacket.hadamardRoster.symm j with ⟨i,g⟩ | g
      · have hj : CCZNodeAuxPacket.hadamardRoster (.inl (i,g)) = j :=
          (congrArg CCZNodeAuxPacket.hadamardRoster h).symm.trans (Equiv.apply_symm_apply _ _)
        subst j
        simp only [Equiv.symm_apply_apply]
        rfl
      · have hj : CCZNodeAuxPacket.hadamardRoster (.inr g) = j :=
          (congrArg CCZNodeAuxPacket.hadamardRoster h).symm.trans (Equiv.apply_symm_apply _ _)
        subst j
        simp only [Equiv.symm_apply_apply]
        rfl
    · rfl
    · rfl

theorem CCZTreeNode.fullBankPacket_equiv {depth : ℕ} (node : CCZTreeNode depth) (m : CCZPublicMembers depth)
    (p : NativeNodeFullBank) :
    node.fullBankPacket m p = Sum.elim (fun t => node.childPacket m t.1 t.2)
      (fun a => .inr (node,a)) (nativeNodeFullBankEquiv p) := by
  rcases p with ⟨i,r | a⟩ | f
  · change (match sixPacketPair.symm r with
      | .inl j => node.childPacket m i j
      | .inr j => .inr (node,CCZNodeAuxPacket.outer j i)) = _
    change _ = Sum.elim (fun t => node.childPacket m t.1 t.2) (fun a => .inr (node,a))
      (match sixPacketPair.symm r with
      | .inl j => .inl (i,j)
      | .inr j => .inr (CCZNodeAuxPacket.outer j i))
    rcases sixPacketPair.symm r with j | j <;> rfl
  · rcases a with ⟨g,b⟩ | (⟨g,e⟩ | ⟨g,b⟩) <;> rfl
  · rfl

/-- Identify the physical two choices of each incoming slot and every
owned auxiliary with precisely the original node packet footprint. -/
theorem CCZTreeNode.fullBankPacket_range {depth : ℕ} (node : CCZTreeNode depth) (m : CCZPublicMembers depth) :
    Set.range (node.fullBankPacket m) = node.honestNodePackets m := by
  ext p
  constructor
  · rintro ⟨a,rfl⟩
    rw [node.fullBankPacket_equiv]
    rcases nativeNodeFullBankEquiv a with ⟨i,r⟩ | a
    · exact node.child_mem_honestNodePackets m i r
    · exact node.owned_mem_honestNodePackets m a
  · intro h
    rcases h with ⟨a,rfl⟩ | ⟨p,rfl⟩
    · refine ⟨nativeNodeFullBankEquiv.symm (.inr a),?_⟩
      rw [node.fullBankPacket_equiv,Equiv.apply_symm_apply]
      rfl
    · refine ⟨nativeNodeFullBankEquiv.symm (.inl p),?_⟩
      rw [node.fullBankPacket_equiv,Equiv.apply_symm_apply]
      rfl

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- The initial full-bank chart and the analytic node input designate
exactly the same physical wire set. -/
theorem fullBankPlace_range (node : CCZTreeNode depth) (m : CCZPublicMembers depth) :
    Set.range (P.fullBankPlace node m) = P.honestNodeWires node m := by
  refine Set.Subset.antisymm (P.fullBankPlace_subset_honestNodeWires node m) ?_
  rintro _ ⟨q,j,hq,rfl⟩
  rw [← node.fullBankPacket_range] at hq
  obtain ⟨a,ha⟩ := hq
  obtain ⟨r,rfl⟩ := (Fintype.equivFin NativeNodeFullBank).symm.surjective a
  refine ⟨(r,j),?_⟩
  exact congrArg (fun p => P.place (p,j)) ha

/-- Only earlier child selections affect the original node's physical
input bank. The current node's member bits can be determined by its
raw transcript without changing these input addresses or the reference. -/
theorem fullBankPlace_agrees (node : CCZTreeNode depth) (a b : CCZPublicMembers depth)
    (hEarlier : ∀ u : CCZTreeNode depth, (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal node).val → a u = b u) :
    P.fullBankPlace node a = P.fullBankPlace node b := by
  apply Function.Embedding.ext
  rintro ⟨r,j⟩
  let q := (Fintype.equivFin NativeNodeFullBank).symm r
  change P.place (node.fullBankPacket a q,j) = P.place (node.fullBankPacket b q,j)
  rcases q with ⟨i,q⟩ | q
  · rcases q with p | p
    · change P.place (node.useInputPacket a i p,j) = P.place (node.useInputPacket b i p,j)
      rw [node.useInputPacket_agrees a b i hEarlier]
    · rfl
  · rfl

end CCZGlobalPreparationLayout

/-- Every independently prepared auxiliary job appears with all of its
physical rows, including both controlled alternatives. -/
def cczPreparedAuxJobEquiv : (Σ a : CCZPreparedAuxJob, Fin a.kind.logicalWires) ≃ CCZPreparedAuxPacket where
  toFun a := a.1.packet a.2
  invFun
    | .inl j => ⟨.inl j,(0 : Fin 1)⟩
    | .inr (.inl j) => ⟨.inr (.inl j),(0 : Fin 1)⟩
    | .inr (.inr (.inl (j,r))) => ⟨.inr (.inr (.inl j)),r⟩
    | .inr (.inr (.inr (j,r))) => ⟨.inr (.inr (.inr j)),PreparationTreeKind.cnotGadgetEndpoints r⟩
  left_inv := by
    rintro ⟨(a | (a | (a | a))),r⟩
    · have he : r = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) r 0
      subst r
      rfl
    · have he : r = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) r 0
      subst r
      rfl
    · rfl
    · change (⟨Sum.inr (Sum.inr (Sum.inr a)),
        PreparationTreeKind.cnotGadgetEndpoints (PreparationTreeKind.cnotGadgetEndpoints.symm r)⟩ :
          Σ a : CCZPreparedAuxJob, Fin a.kind.logicalWires) = _
      exact congrArg (fun q : Fin PreparationTreeKind.cnotPair.logicalWires => (⟨Sum.inr (Sum.inr (Sum.inr a)),q⟩ : Σ a : CCZPreparedAuxJob, Fin a.kind.logicalWires))
        (PreparationTreeKind.cnotGadgetEndpoints.apply_symm_apply r)
  right_inv := by
    rintro (a | (a | (⟨a,r⟩ | ⟨a,r⟩)))
    · rfl
    · rfl
    · rfl
    · change Sum.inr (Sum.inr (Sum.inr (a,PreparationTreeKind.cnotGadgetEndpoints.symm
        (PreparationTreeKind.cnotGadgetEndpoints r)))) = _
      rw [Equiv.symm_apply_apply]

/-- One original child magic resource or one of the node's 271
independently distilled auxiliary jobs. -/
abbrev NativeNodePreparedFactor := Fin 14 ⊕ CCZPreparedAuxJob

def NativeNodePreparedFactor.kind : NativeNodePreparedFactor → PreparationTreeKind
  | .inl _ => .ccz
  | .inr a => a.kind

private def nativeNodePreparedPacket :
    (Σ a : NativeNodePreparedFactor, Fin a.kind.logicalWires) ≃ ((Fin 14 × Fin 3) ⊕ CCZNodeAuxPacket) where
  toFun
    | ⟨.inl i,r⟩ => .inl (i,r)
    | ⟨.inr a,r⟩ => .inr (a.nodePacket r)
  invFun
    | .inl (i,r) => ⟨.inl i,r⟩
    | .inr a =>
      let z := cczPreparedAuxJobEquiv.symm (cczPreparedAuxPacketEquiv a)
      ⟨.inr z.1,z.2⟩
  left_inv := by
    rintro ⟨a | a,r⟩
    · rfl
    · change Fin a.kind.logicalWires at r
      change (let z := cczPreparedAuxJobEquiv.symm (cczPreparedAuxPacketEquiv (a.nodePacket r))
              (⟨Sum.inr z.1,z.2⟩ : Σ b : NativeNodePreparedFactor, Fin b.kind.logicalWires)) = _
      have hz : cczPreparedAuxJobEquiv.symm (cczPreparedAuxPacketEquiv (a.nodePacket r)) = ⟨a,r⟩ := by
        rw [a.nodePacket_chart]
        exact cczPreparedAuxJobEquiv.symm_apply_apply ⟨a,r⟩
      rw [hz]
  right_inv := by
    rintro (⟨i,r⟩ | a)
    · rfl
    · let z := cczPreparedAuxJobEquiv.symm (cczPreparedAuxPacketEquiv a)
      change Sum.inr (cczPreparedAuxPacketEquiv.symm (cczPreparedAuxJobEquiv z)) = _
      rw [show cczPreparedAuxJobEquiv z = cczPreparedAuxPacketEquiv a from cczPreparedAuxJobEquiv.apply_symm_apply _,
        Equiv.symm_apply_apply]

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- The complete physical input chart, grouped by its 285 independently
prepared resource factors and the original outside reference. -/
def nativeNodePreparedBasis (node : CCZTreeNode depth) (m : CCZPublicMembers depth) :
    Qubits ambient ≃ ((∀ a : NativeNodePreparedFactor, RegisterBasis v a.kind.logicalWires) ×
      AmbientPacketReference (P.fullBankPlace node m)) :=
  let e := nativeNodePreparedPacket.trans nativeNodeFullBankEquiv.symm
  (P.fullNodeBankBasis node m).trans
    ((((Equiv.arrowCongr e.symm (Equiv.refl (Report v))).trans
      (Equiv.piCurry fun _ _ => Report v))).prodCongr (Equiv.refl _))

theorem nativeNodePreparedBasis_ref (node : CCZTreeNode depth) (m : CCZPublicMembers depth) (x : Qubits ambient) :
    (P.nativeNodePreparedBasis node m x).2 = (ambientPacketBasis (P.fullBankPlace node m) x).2 := rfl

theorem nativeNodePreparedBasis_placed (node : CCZTreeNode depth) (m : CCZPublicMembers depth)
    (x : Qubits ambient) (a : NativeNodePreparedFactor) (r : Fin a.kind.logicalWires) :
    (P.nativeNodePreparedBasis node m x).1 a r =
      P.decoderPacketReport x (Sum.elim (fun p => node.childPacket m p.1 p.2)
        (fun p => .inr (node,p)) (nativeNodePreparedPacket ⟨a,r⟩)) := by
  let t := nativeNodePreparedPacket ⟨a,r⟩
  funext j
  change (P.fullNodeBankBasis node m x).1 (nativeNodeFullBankEquiv.symm t) j = _
  rw [P.fullNodeBankBasis_at,node.fullBankPacket_equiv,Equiv.apply_symm_apply]
  rfl

theorem nativeNodePreparedBasis_child (node : CCZTreeNode depth) (m : CCZPublicMembers depth)
    (x : Qubits ambient) (i : Fin 14) (r : Fin 3) :
    (P.nativeNodePreparedBasis node m x).1 (.inl i) r = P.decoderPacketReport x (node.childPacket m i r) :=
  P.nativeNodePreparedBasis_placed node m x (.inl i) r

theorem nativeNodePreparedBasis_aux (node : CCZTreeNode depth) (m : CCZPublicMembers depth)
    (x : Qubits ambient) (a : CCZPreparedAuxJob) (r : Fin a.kind.logicalWires) :
    (P.nativeNodePreparedBasis node m x).1 (.inr a) r = P.decoderPacketReport x (.inr (node,a.nodePacket r)) :=
  P.nativeNodePreparedBasis_placed node m x (.inr a) r

end CCZGlobalPreparationLayout

end
end QSampVerif.TriorthogonalCCZ
