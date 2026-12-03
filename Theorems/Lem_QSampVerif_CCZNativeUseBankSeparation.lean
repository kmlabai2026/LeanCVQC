import Theorems.Lem_QSampVerif_CCZNativeParallelUseInput

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2200000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation

/-- Original auxiliary slots of one injection. Both controlled members
occupy their own distinct slots even though only one is later addressed. -/
abbrev UseBankAux := (Fin 4 × Fin 2) ⊕ ((Fin 3 × GadgetEndpoint 2) ⊕ (Fin 3 × Fin 2))

abbrev UseBankPacket := Fin 6 ⊕ UseBankAux

private def useBankAuxPacket (i : Fin 14) : UseBankAux → CCZNodeAuxPacket
  | .inl (g,s) => CCZNodeAuxPacket.useH i g s
  | .inr (.inl (g,e)) => CCZNodeAuxPacket.gadget i g e
  | .inr (.inr (g,s)) => CCZNodeAuxPacket.lower i g s

private theorem useBankAuxPacket_ne_outer (i : Fin 14) (a : UseBankAux) (r : Fin 3) (j : Fin 14) :
    useBankAuxPacket i a ≠ CCZNodeAuxPacket.outer r j := by
  rcases a with ⟨a,b⟩ | (⟨a,b⟩ | ⟨a,b⟩) <;> (intro h; cases h)

private theorem useBankAuxPacket_injective : Function.Injective (fun x : Fin 14 × UseBankAux => useBankAuxPacket x.1 x.2) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  change useBankAuxPacket i a = useBankAuxPacket j b at h
  rcases a with ⟨g,s⟩ | (⟨g,e⟩ | ⟨g,s⟩) <;>
    rcases b with ⟨k,t⟩ | (⟨k,e'⟩ | ⟨k,t⟩)
  · change CCZNodeAuxPacket.useH i g s = CCZNodeAuxPacket.useH j k t at h
    simp only [CCZNodeAuxPacket.useH,CCZNodeAuxPacket.hadamard,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq] at h
    have he : (i,g) = (j,k) := Sum.inl.inj (CCZNodeAuxPacket.hadamardRoster.injective h.1)
    exact Prod.ext (congrArg (Prod.fst : Fin 14 × Fin 4 → Fin 14) he)
      (congrArg Sum.inl (Prod.ext (congrArg Prod.snd he) h.2))
  · cases h
  · cases h
  · cases h
  · have he : (i,g,e) = (j,k,e') := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))
    exact Prod.ext (congrArg (Prod.fst : Fin 14 × (Fin 3 × GadgetEndpoint 2) → Fin 14) he)
      (congrArg (fun t : Fin 3 × GadgetEndpoint 2 => (Sum.inr (Sum.inl t) : UseBankAux)) (congrArg Prod.snd he))
  · cases h
  · cases h
  · cases h
  · have he : (i,g,s) = (j,k,t) := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))
    exact Prod.ext (congrArg (Prod.fst : Fin 14 × (Fin 3 × Fin 2) → Fin 14) he)
      (congrArg (fun t : Fin 3 × Fin 2 => (Sum.inr (Sum.inr t) : UseBankAux)) (congrArg Prod.snd he))

namespace CCZTreeNode

variable {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- The full original packet bank of a single invocation: the six incoming
packets and every preallocated resource, including both branch alternatives. -/
def useBankPacket (i : Fin 14) : UseBankPacket → CCZTreePacket depth
  | .inl r => node.useInputPacket member i r
  | .inr a => .inr (node,useBankAuxPacket i a)

private theorem useInput_ne_useAux (i j : Fin 14) (r : Fin 6) (a : UseBankAux) :
    node.useInputPacket member i r ≠ .inr (node,useBankAuxPacket j a) := by
  intro h
  let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  change (match E.symm r with
      | .inl s => node.childPacket member i s
      | .inr s => Sum.inr (node,CCZNodeAuxPacket.outer s i)) = .inr (node,useBankAuxPacket j a) at h
  cases hr : E.symm r with
  | inl s => exact node.childPacket_ne_fresh member i s _ (by simpa only [hr] using h)
  | inr s =>
    rw [hr] at h
    exact useBankAuxPacket_ne_outer j a s i (congrArg Prod.snd (Sum.inr.inj h.symm))

theorem useBankPacket_injective : Function.Injective (fun x : Fin 14 × UseBankPacket => node.useBankPacket member x.1 x.2) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  change node.useBankPacket member i a = node.useBankPacket member j b at h
  rcases a with r | a <;> rcases b with s | b
  · have he : (i,r) = (j,s) := (node.parallelUseInput member).injective h
    exact Prod.ext (congrArg (Prod.fst : Fin 14 × Fin 6 → Fin 14) he)
      (congrArg Sum.inl (congrArg Prod.snd he))
  · exact (node.useInput_ne_useAux member i j r b h).elim
  · exact (node.useInput_ne_useAux member j i s a h.symm).elim
  · have he : (i,a) = (j,b) := useBankAuxPacket_injective (congrArg Prod.snd (Sum.inr.inj h))
    exact Prod.ext (congrArg (Prod.fst : Fin 14 × UseBankAux → Fin 14) he)
      (congrArg Sum.inr (congrArg Prod.snd he))

theorem readRole_mem_useBank (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10) (r : Fin (cczUseReadRoleCount s)) :
    node.readRole member split tracks i s r ∈ Set.range (node.useBankPacket member i) := by
  let property (x : CCZResolvedUsePacket) := node.resolveUseAddress member i x ∈ Set.range (node.useBankPacket member i)
  have hIncoming (r : Fin 6) : property (.inl r) := ⟨.inl r,rfl⟩
  have hH (g : Fin 4) (e : Fin 2) : property (.inr (CCZNodeAuxPacket.useH i g e)) := ⟨.inr (.inl (g,e)),rfl⟩
  have hG (g : Fin 3) (e : GadgetEndpoint 2) : property (.inr (CCZNodeAuxPacket.gadget i g e)) := ⟨.inr (.inr (.inl (g,e))),rfl⟩
  have hL (g : Fin 3) (e : Fin 2) : property (.inr (CCZNodeAuxPacket.lower i g e)) := ⟨.inr (.inr (.inr (g,e))),rfl⟩
  exact cczUseReadRole_cases split tracks (member node) i property hIncoming hH hG hL s r

/-- The original packet identity of each command role in the whole bank.
The same chart applies when earlier raw reports select the other member. -/
noncomputable def useReadBankRole (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10) : Fin (cczUseReadRoleCount s) ↪ UseBankPacket where
  toFun r := Classical.choose (node.readRole_mem_useBank member split tracks i s r)
  inj' := by
    intro a b h
    have ha := Classical.choose_spec (node.readRole_mem_useBank member split tracks i s a)
    have hb := Classical.choose_spec (node.readRole_mem_useBank member split tracks i s b)
    exact (node.readRole member split tracks i s).injective (ha.symm.trans ((congrArg (node.useBankPacket member i) h).trans hb))

theorem useReadBankRole_eq (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10) (r : Fin (cczUseReadRoleCount s)) :
    node.useBankPacket member i (node.useReadBankRole member split tracks i s r) = node.readRole member split tracks i s r :=
  Classical.choose_spec (node.readRole_mem_useBank member split tracks i s r)

end CCZTreeNode

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

noncomputable def useBankWires (i : Fin 14) : Set (Fin ambient) :=
  Set.range (fun p : UseBankPacket × Fin (3*7^v) => P.place (node.useBankPacket member i p.1,p.2))

/-- Other invocations' reports and resources can stay entangled without
being overwritten or measured by the current invocation. -/
theorem useBankWires_disjoint {i j : Fin 14} (h : i ≠ j) : Disjoint (P.useBankWires node member i) (P.useBankWires node member j) := by
  rw [Set.disjoint_left]
  rintro wire ⟨⟨a,r⟩,ha⟩ ⟨⟨b,s⟩,hb⟩
  have he : (i,a) = (j,b) := node.useBankPacket_injective member (congrArg Prod.fst (P.place.injective (ha.trans hb.symm)))
  exact h (congrArg Prod.fst he)

theorem useReadPlace_mem_useBank (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10) (r : Fin (cczUseReadRoleCount s)) (j : Fin (3*7^v)) :
    P.useReadPlace node member split tracks i s (r,j) ∈ P.useBankWires node member i := by
  obtain ⟨a,ha⟩ := node.readRole_mem_useBank member split tracks i s r
  exact ⟨(a,j),congrArg (fun x => P.place (x,j)) ha⟩

/-- Each actual gate wire is a column of one of the command's original
packet operands, including the two prelude groups. -/
theorem useEval_support_role (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10)
    (g : Instr ambient) (hg : g ∈ (packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s)
      (P.useReadPlace node member split tracks i s)).circ.flatten) (j : Fin ambient) (hj : j ∈ g.support) :
    ∃ r k, P.useReadPlace node member split tracks i s (r,k) = j := by
  let q := P.useReadPlace node member split tracks i s
  change g ∈ (packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) q).circ.flatten at hg
  rw [packetCliffordEval_circuit] at hg
  obtain ⟨L,hL,hGate⟩ := List.mem_flatten.mp hg
  obtain ⟨op,_,hOp⟩ := List.mem_flatMap.mp hL
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hOp
  rcases List.mem_singleton.mp hGate with rfl
  have he : (Steane.embedInstr (op.operands.trans (placedPacketColumn q k)) op.instruction).support =
      op.instruction.support.map (op.operands.trans (placedPacketColumn q k)) := by
    cases op.instruction <;> simp [Steane.embedInstr,Instr.support]
  rw [he] at hj
  obtain ⟨r,_,rfl⟩ := Finset.mem_map.mp hj
  exact ⟨op.operands r,k,rfl⟩

/-- All actual gates of all ten cuts at an invocation are confined to its
one original wire bank, for every adaptive member choice. -/
theorem useEval_support (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10)
    (g : Instr ambient) (hg : g ∈ (packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s)
      (P.useReadPlace node member split tracks i s)).circ.flatten) (j : Fin ambient) (hj : j ∈ g.support) :
    j ∈ P.useBankWires node member i := by
  obtain ⟨r,k,rfl⟩ := P.useEval_support_role node member split tracks i s g hg j hj
  exact P.useReadPlace_mem_useBank node member split tracks i s r k

/-- The original reply list is contained in the same invocation bank. -/
theorem useEval_reports (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10) (j : Fin ambient)
    (hj : j ∈ (packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s)
      (P.useReadPlace node member split tracks i s)).outW) : j ∈ P.useBankWires node member i := by
  change j ∈ (cczUseReadWord s).flatMap (fun r => List.ofFn fun k : Fin (3*7^v) =>
    P.useReadPlace node member split tracks i s (r,k)) at hj
  obtain ⟨r,_,h⟩ := List.mem_flatMap.mp hj
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp h
  exact P.useReadPlace_mem_useBank node member split tracks i s r k

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
