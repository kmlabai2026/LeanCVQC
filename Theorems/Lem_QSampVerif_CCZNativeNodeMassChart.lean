import Theorems.Lem_QSampVerif_CCZNativeDecoderTerminalChart
import Theorems.Lem_QSampVerif_CCZNativePlacedNodeSpectator
import Theorems.Lem_QSampVerif_CCZNativePlacedNodeFresh
import Theorems.Lem_QSampVerif_CCZNativeUseMemberOrder
import Theorems.Lem_QSampVerif_CCZNativeLocalTerminalRecord
import Theorems.Lem_QSampVerif_CCZNativeTreeWires

set_option autoImplicit false
set_option maxRecDepth 11500
set_option maxHeartbeats 4700000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical

noncomputable section

/-- The complete packet footprint of an original native node consists
of its fourteen disjoint use banks and its unopened syndrome/decoder bank. -/
abbrev NativeNodeFullBank := (Fin 14 × UseBankPacket) ⊕ NodePostUseFresh

private theorem nodePostUseFreshPacket_injective : Function.Injective nodePostUseFreshPacket := by
  rintro (⟨r,c⟩ | (⟨r,c⟩ | ⟨g,b⟩)) (⟨t,d⟩ | (⟨t,d⟩ | ⟨h,s⟩)) he
  · exact congrArg Sum.inl (Sum.inl.inj (Sum.inr.inj he))
  · cases he
  · cases he
  · cases he
  · exact congrArg (Sum.inr ∘ Sum.inl) (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj he)))
  · cases he
  · cases he
  · cases he
  · have h' := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj he)))
    exact congrArg (Sum.inr ∘ Sum.inr) (Prod.ext (Sum.inr.inj
      (CCZNodeAuxPacket.hadamardRoster.injective (congrArg Prod.fst h'))) (congrArg (fun q : Fin 67 × Fin 2 => q.2) h'))

def CCZTreeNode.fullBankPacket {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth) :
    NativeNodeFullBank ↪ CCZTreePacket depth where
  toFun
    | .inl (i,p) => node.useBankPacket member i p
    | .inr p => .inr (node,nodePostUseFreshPacket p)
  inj' := by
    intro a b h
    rcases a with ⟨i,p⟩ | p <;> rcases b with ⟨j,q⟩ | q
    · exact congrArg Sum.inl (node.useBankPacket_injective member (a₁ := (i,p)) (a₂ := (j,q)) h)
    · exact (useBankPacket_ne_postUseFresh node member i p q h).elim
    · exact (useBankPacket_ne_postUseFresh node member j q p h.symm).elim
    · exact congrArg Sum.inr (nodePostUseFreshPacket_injective (congrArg Prod.snd (Sum.inr.inj h)))

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

private def fullBankIndex : NativeNodeFullBank ≃ Fin (Fintype.card NativeNodeFullBank) := Fintype.equivFin _

def fullBankPlace (node : CCZTreeNode depth) (member : CCZPublicMembers depth) :
    Fin (Fintype.card NativeNodeFullBank) × Fin (3*7^v) ↪ Fin ambient :=
  CCZTreeNode.placePackets (fullBankIndex.symm.toEmbedding.trans (node.fullBankPacket member)) P.place

/-- Split the physical quantum basis into all original node packets and
the untouched reference, keeping each tetra-gadget member's physical
label and all earlier raw registers. -/
def fullNodeBankBasis (node : CCZTreeNode depth) (member : CCZPublicMembers depth) :
    Qubits ambient ≃ ((NativeNodeFullBank → Report v) × AmbientPacketReference (P.fullBankPlace node member)) :=
  (ambientPacketBasis (P.fullBankPlace node member)).trans
    ((Equiv.arrowCongr fullBankIndex.symm (Equiv.refl (Report v))).prodCongr (Equiv.refl _))

theorem fullNodeBankBasis_at (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (x : Qubits ambient) (p : NativeNodeFullBank) (j : Positions v) :
    (P.fullNodeBankBasis node member x).1 p j = packetBit (x (P.place (node.fullBankPacket member p,finProdFinEquiv j))) := by
  change (ambientPacketBasis (P.fullBankPlace node member) x).1 (fullBankIndex p) j = _
  rw [ambientPacketBasis_used]
  change packetBit (x (P.place (node.fullBankPacket member (fullBankIndex.symm (fullBankIndex p)),finProdFinEquiv j))) = _
  rw [Equiv.symm_apply_apply]

theorem fullNodeBankBasis_use (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (order : Fin 14 → Fin 3 → Bool) (i : Fin 14) (x : Qubits ambient)
    (a : UseBankPacket) (j : Positions v) :
    (ambientPacketBasis (orderedNativeUsePlace (order i) (P.useBankPlace node member i)) x).1 (useBankPacketIndex a) j =
      (P.fullNodeBankBasis node member x).1 (.inl (i,nativeUseMemberPacketPerm (order i) a)) j := by
  rw [P.fullNodeBankBasis_at,ambientPacketBasis_used]
  change packetBit (x (P.useBankPlace node member i (nativeUseMemberPerm (order i) (useBankPacketIndex a),finProdFinEquiv j))) = _
  rw [nativeUseMemberPerm_packet,P.useBankPlace_packet]
  rfl

end CCZGlobalPreparationLayout

/-- The 42 active data packets and 58 fresh syndrome/decoder packets
are rearranged into the 36 syndrome reports, eleven Bell pairs and 42
terminal data packets by the same physical address permutation. -/
def nativeNodeTailBasis (v : ℕ) :
    ((Fin 14 → RegisterBasis v 3) × (NodePostUseFresh → Report v)) ≃
      (SyndromeRegisters (Report v) × ((Fin 11 → BellRecord v) × RegisterBasis v 42)) := by
  let T := Report v
  let rawBell : (Fin 11 × Fin 2 → T) ≃ (Fin 11 → T × T) :=
    (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ =>
      (Equiv.arrowCongr (Equiv.swap 0 (1 : Fin 2)) (Equiv.refl T)).trans (finTwoArrowEquiv T))
  let rawSyndrome : (NodePostUseFresh → T) ≃
      ((Fin 3 → Fin 3 → T) × ((Fin 3 → Fin 9 → T) × (Fin 11 × Fin 2 → T))) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).trans
      ((Equiv.curry _ _ _).prodCongr ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        ((Equiv.curry _ _ _).prodCongr (Equiv.refl _))))
  let rearrange : ((Fin 14 → RegisterBasis v 3) ×
      ((Fin 3 → Fin 3 → T) × ((Fin 3 → Fin 9 → T) × (Fin 11 × Fin 2 → T)))) ≃
      ((Fin 3 → Fin 9 → T) × (Fin 3 → Fin 3 → T)) × ((Fin 3 × Fin 14 → T) × (Fin 11 × Fin 2 → T)) :=
    { toFun := fun p => ((p.2.2.1,p.2.1),(fun q => p.1 q.2 q.1,p.2.2.2))
      invFun := fun p => (fun i r => p.2.1 (r,i),(p.1.2,p.1.1,p.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let move : ((Fin 3 × Fin 14 → T) × (Fin 11 × Fin 2 → T)) ≃
      ((Fin 11 → BellRecord v) × RegisterBasis v 42) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
      ((Equiv.arrowCongr decoderTerminalRelabelEquiv (Equiv.refl T)).trans
        ((Equiv.sumArrowEquivProdArrow _ _ _).trans
          (((Equiv.arrowCongr (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42) (Equiv.refl T)).prodCongr rawBell).trans
            (Equiv.prodComm _ _))))
  exact ((Equiv.refl _).prodCongr rawSyndrome).trans
    (rearrange.trans ((Equiv.refl _).prodCongr move))

/-- The terminal basis separates the complete physical node's report
registers, unused alternatives, final work packets, and outside reference. -/
abbrev NativeNodeTerminalBasis (v : ℕ) (Ref : Type) :=
  ((Fin 14 → (CCZGlobalPreparationLayout.UseBankReports v × (Fin 3 → Fin 2 → Report v)) ×
      (Fin 3 → GadgetMemberEndpoint 2 → Report v)) ×
    (SyndromeRegisters (Report v) × ((Fin 11 → BellRecord v) × RegisterBasis v 42))) × Ref

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- The actual node basis in readout order, using the original secret order
of each prepared two-member resource. -/
def fullNodeTerminalBasis (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (chosen order : Fin 14 → Fin 3 → Bool) :
    Qubits ambient ≃ NativeNodeTerminalBasis v (AmbientPacketReference (P.fullBankPlace node member)) := by
  let T := Report v
  let U := UseBankReports v × (Fin 3 → Fin 2 → T)
  let I := Fin 3 → GadgetMemberEndpoint 2 → T
  let packet (i : Fin 14) : (UseBankPacket → T) ≃ (U × (RegisterBasis v 3 × I)) :=
    (Equiv.arrowCongr ((nativeUseMemberPacketPerm (order i)).symm.trans useBankPacketIndex) (Equiv.refl T)).trans
      (localTerminalUseBasis v split tr (chosen i) i)
  let localParts : (NativeNodeFullBank → T) ≃ (Fin 14 → U × (RegisterBasis v 3 × I)) × (NodePostUseFresh → T) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).trans
      (((Equiv.curry _ _ _).trans (Equiv.piCongrRight packet)).prodCongr (Equiv.refl _))
  let gather : ((Fin 14 → U × (RegisterBasis v 3 × I)) × (NodePostUseFresh → T)) ≃
      ((Fin 14 → U × I) × ((Fin 14 → RegisterBasis v 3) × (NodePostUseFresh → T))) :=
    { toFun := fun p => ((fun i => ((p.1 i).1,(p.1 i).2.2)),((fun i => (p.1 i).2.1),p.2))
      invFun := fun p => ((fun i => ((p.1 i).1,(p.2.1 i,(p.1 i).2))),p.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (P.fullNodeBankBasis node member).trans
    ((localParts.trans (gather.trans ((Equiv.refl _).prodCongr (nativeNodeTailBasis v)))).prodCongr (Equiv.refl _))

theorem fullNodeTerminalBasis_ref (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (chosen order : Fin 14 → Fin 3 → Bool) (x : Qubits ambient) :
    (P.fullNodeTerminalBasis node member split tr chosen order x).2 = (ambientPacketBasis (P.fullBankPlace node member) x).2 := rfl

theorem fullNodeTerminalBasis_use (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (chosen order : Fin 14 → Fin 3 → Bool) (x : Qubits ambient) (i : Fin 14) :
    let a := (ambientPacketBasis (orderedNativeUsePlace (order i) (P.useBankPlace node member i)) x).1
    let b := localTerminalUseBasis v split tr (chosen i) i a
    (P.fullNodeTerminalBasis node member split tr chosen order x).1.1 i = (b.1,b.2.2) := by
  intro a b
  let z : RegisterBasis v (Fintype.card UseBankPacket) := fun j =>
    (P.fullNodeBankBasis node member x).1 (.inl (i,nativeUseMemberPacketPerm (order i) (useBankPacketIndex.symm j)))
  have h : a = z := by
    funext j p
    obtain ⟨w,rfl⟩ := useBankPacketIndex.surjective j
    change (ambientPacketBasis (orderedNativeUsePlace (order i) (P.useBankPlace node member i)) x).1
      (useBankPacketIndex w) p = _
    change _ = (P.fullNodeBankBasis node member x).1 (.inl (i,nativeUseMemberPacketPerm (order i)
      (useBankPacketIndex.symm (useBankPacketIndex w)))) p
    rw [Equiv.symm_apply_apply]
    exact P.fullNodeBankBasis_use node member order i x w p
  rw [show b = localTerminalUseBasis v split tr (chosen i) i z from congrArg (localTerminalUseBasis v split tr (chosen i) i) h]
  rfl

end CCZGlobalPreparationLayout

private def decoderInputBankReports {v : ℕ}
    (work : Fin 14 → RegisterBasis v 3) (fresh : NodePostUseFresh → Report v) :
    NativeDecoderBank → Report v :=
  Sum.elim (fun p => work p.2 p.1) (fun p => fresh (.inr (.inr p)))

theorem nativeNodeTailBasis_syndrome {v : ℕ} (work : Fin 14 → RegisterBasis v 3) (fresh : NodePostUseFresh → Report v) :
    (nativeNodeTailBasis v (work,fresh)).1 =
      (fun r c => fresh (.inr (.inl (r,c))),fun r c => fresh (.inl (r,c))) := rfl

theorem nativeNodeTailBasis_work {v : ℕ} (work : Fin 14 → RegisterBasis v 3) (fresh : NodePostUseFresh → Report v)
    (j : Fin 42) :
    (nativeNodeTailBasis v (work,fresh)).2.2 j =
      decoderInputBankReports work fresh (decoderTerminalRelabelEquiv
        (.inl ((finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j))) := rfl

theorem nativeNodeTailBasis_bell {v : ℕ} (work : Fin 14 → RegisterBasis v 3) (fresh : NodePostUseFresh → Report v)
    (g : Fin 11) :
    (nativeNodeTailBasis v (work,fresh)).2.1 g =
      (decoderInputBankReports work fresh (decoderTerminalRelabelEquiv (.inr (g,1))),
        decoderInputBankReports work fresh (decoderTerminalRelabelEquiv (.inr (g,0)))) := rfl

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

def orderedNodeUseBasis (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (order : Fin 14 → Fin 3 → Bool) (x : Qubits ambient) (i : Fin 14) :
    RegisterBasis v (Fintype.card UseBankPacket) :=
  (ambientPacketBasis (orderedNativeUsePlace (order i) (P.useBankPlace node member i)) x).1

theorem fullNodeTerminalBasis_tail (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (chosen order : Fin 14 → Fin 3 → Bool) (x : Qubits ambient) :
    (P.fullNodeTerminalBasis node member split tr chosen order x).1.2 =
      nativeNodeTailBasis v
        ((fun i => (localTerminalUseBasis v split tr (chosen i) i (P.orderedNodeUseBasis node member order x i)).2.1),
          fun f => (P.fullNodeBankBasis node member x).1 (.inr f)) := by
  apply congrArg (nativeNodeTailBasis v)
  refine Prod.ext (funext fun i => ?_) rfl
  have h : P.orderedNodeUseBasis node member order x i =
      fun j => (P.fullNodeBankBasis node member x).1 (.inl (i,nativeUseMemberPacketPerm (order i) (useBankPacketIndex.symm j))) := by
    funext j p
    obtain ⟨w,rfl⟩ := useBankPacketIndex.surjective j
    simpa only [orderedNodeUseBasis,Equiv.symm_apply_apply] using P.fullNodeBankBasis_use node member order i x w p
  exact congrArg (fun z => (localTerminalUseBasis v split tr (chosen i) i z).2.1) h.symm

/-- The terminal chart reads the actual placed syndrome outcomes, Bell
outcomes, and final 42 work packet reports. -/
theorem fullNodeTerminalBasis_tail_readout (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (chosen order : Fin 14 → Fin 3 → Bool) (x : Qubits ambient)
    (hMember : ∀ i, member node i = orderedNativeUseMembers (chosen i) (order i)) :
    (P.fullNodeTerminalBasis node member split tr chosen order x).1.2 =
      (P.syndromeBasisReport node member x,(fun g => P.decoderBasisBellReport node member g x,
        P.decoderWorkingReport node member 11 x)) := by
  rw [P.fullNodeTerminalBasis_tail]
  let work (i : Fin 14) := (localTerminalUseBasis v split tr (chosen i) i (P.orderedNodeUseBasis node member order x i)).2.1
  let fresh (f : NodePostUseFresh) := (P.fullNodeBankBasis node member x).1 (.inr f)
  have hD (a : NativeDecoderBank) : decoderInputBankReports work fresh a =
      P.decoderPacketReport x (.inr (node,decoderBankAux (member node) a)) := by
    rcases a with ⟨r,i⟩ | ⟨g,b⟩
    · funext p
      change (P.orderedNodeUseBasis node member order x i) (useBankPacketIndex (useBankWorkingRole (chosen i) 10 r)) p = _
      rw [orderedNodeUseBasis,P.fullNodeBankBasis_use]
      rw [show nativeUseMemberPacketPerm (order i) (useBankWorkingRole (chosen i) 10 r) =
          useBankWorkingRole (member node i) 10 r by
        apply useBankPacketIndex.injective
        rw [← nativeUseMemberPerm_packet,hMember]
        exact nativeUseMemberPerm_working_final (chosen i) (order i) r]
      rw [P.fullNodeBankBasis_at]
      change packetBit (x (P.place (node.useWorkingBank member i 10 r,finProdFinEquiv p))) = _
      rw [node.useWorkingBank_terminal]
      rfl
    · funext p
      exact P.fullNodeBankBasis_at node member x (.inr (.inr (.inr (g,b)))) p
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [P.syndromeBasisReport_eq,nativeNodeTailBasis_syndrome]
    refine Prod.ext (funext fun r => funext fun c => funext fun p => ?_)
      (funext fun r => funext fun c => funext fun p => ?_)
    · change fresh (.inr (.inl (r,c))) p =
        (ambientPacketBasis (P.syndromePlace node member) x).1 (syndromeZSite r c) p
      rw [show fresh (.inr (.inl (r,c))) p =
        packetBit (x (P.place (.inr (node,CCZNodeAuxPacket.checkZ r c),finProdFinEquiv p))) from
        P.fullNodeBankBasis_at node member x (.inr (.inr (.inl (r,c)))) p,ambientPacketBasis_used]
      change _ = packetBit (x (P.place (node.syndromePacket member (syndromeSites (.inr (.inr (r,c)))),finProdFinEquiv p)))
      change _ = packetBit (x (P.place (.inr (node,match syndromeSites.symm (syndromeSites (.inr (.inr (r,c)))) with
        | .inl (s,i) => CCZNodeAuxPacket.useOutput (member node i) i s
        | .inr (.inl (s,c)) => CCZNodeAuxPacket.checkX s c
        | .inr (.inr (s,c)) => CCZNodeAuxPacket.checkZ s c),finProdFinEquiv p)))
      rw [Equiv.symm_apply_apply]
    · change fresh (.inl (r,c)) p =
        (ambientPacketBasis (P.syndromePlace node member) x).1 (syndromeXSite r c) p
      rw [show fresh (.inl (r,c)) p =
        packetBit (x (P.place (.inr (node,CCZNodeAuxPacket.checkX r c),finProdFinEquiv p))) from
        P.fullNodeBankBasis_at node member x (.inr (.inl (r,c))) p,ambientPacketBasis_used]
      change _ = packetBit (x (P.place (.inr (node,match syndromeSites.symm (syndromeSites (.inr (.inl (r,c)))) with
        | .inl (s,i) => CCZNodeAuxPacket.useOutput (member node i) i s
        | .inr (.inl (s,c)) => CCZNodeAuxPacket.checkX s c
        | .inr (.inr (s,c)) => CCZNodeAuxPacket.checkZ s c),finProdFinEquiv p)))
      rw [Equiv.symm_apply_apply]
  · funext g
    change (nativeNodeTailBasis v (work,fresh)).2.1 g = _
    rw [nativeNodeTailBasis_bell]
    refine Prod.ext ?_ ?_
    · change decoderInputBankReports work fresh (decoderTerminalRelabelEquiv (.inr (g,1))) = _
      rw [hD,show decoderBankAux (member node) (decoderTerminalRelabelEquiv (.inr (g,1))) =
        (cczDecoderBellPacketChoice g 0).selected (member node) from decoderBankAux_terminalRead (member node) g 0]
      funext p
      exact (ambientPacketBasis_used (P.decoderBellPlace node member g) x 0 p).symm
    · change decoderInputBankReports work fresh (decoderTerminalRelabelEquiv (.inr (g,0))) = _
      rw [hD,show decoderBankAux (member node) (decoderTerminalRelabelEquiv (.inr (g,0))) =
        (cczDecoderBellPacketChoice g 1).selected (member node) from decoderBankAux_terminalRead (member node) g 1]
      funext p
      exact (ambientPacketBasis_used (P.decoderBellPlace node member g) x 1 p).symm
  · funext j
    change (nativeNodeTailBasis v (work,fresh)).2.2 j = _
    rw [nativeNodeTailBasis_work,hD,decoderBankAux_terminalWork]
    rfl

/-- Every full-bank wire is an original node wire, so its complement
retains every amplitude coordinate used by the original outside factor. -/
theorem fullBankPlace_subset_honestNodeWires (node : CCZTreeNode depth) (member : CCZPublicMembers depth) :
    Set.range (P.fullBankPlace node member) ⊆ P.honestNodeWires node member := by
  rintro _ ⟨⟨j,k⟩,rfl⟩
  let p := fullBankIndex.symm j
  have hp : node.fullBankPacket member p ∈ node.honestNodePackets member := by
    rcases p with ⟨i,a⟩ | a
    · exact node.useBank_mem_honestNodePackets member i a
    · exact node.owned_mem_honestNodePackets member (nodePostUseFreshPacket a)
  exact ⟨node.fullBankPacket member p,k,hp,rfl⟩

def fullBankOutside (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (r : AmbientPacketReference (P.fullBankPlace node member)) : P.HonestOutsideNode node member :=
  fun j => r ⟨j.val,fun h => j.property (P.fullBankPlace_subset_honestNodeWires node member h)⟩

theorem fullNodeTerminalBasis_outside (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (chosen order : Fin 14 → Fin 3 → Bool) (x : Qubits ambient) :
    P.fullBankOutside node member (P.fullNodeTerminalBasis node member split tr chosen order x).2 =
      P.outsideNodeWord node member x := by
  rw [P.fullNodeTerminalBasis_ref]
  funext j
  exact ambientPacketBasis_unused (P.fullBankPlace node member) x _

end CCZGlobalPreparationLayout

end
end QSampVerif.TriorthogonalCCZ
