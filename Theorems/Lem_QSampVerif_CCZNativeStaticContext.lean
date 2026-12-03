import Theorems.Lem_QSampVerif_CCZNativePlacedContext

set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 2200000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

private theorem fixed_choice (p : CCZNodeAuxPacket) (member : Fin 14 → Fin 3 → Bool) :
    (CCZPacketChoice.fixed p).selected member = p := by
  unfold CCZPacketChoice.fixed CCZPacketChoice.selected
  split <;> rfl

private theorem auxRoleTable_polytime {roles : ℕ} (plan : Fin roles → CCZPacketChoice) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth)
    (member : CCZPublicMembers depth) (placed : Fin roles ↪ CCZTreePacket depth),
    (∀ r, placed r = .inr (node,(plan r).selected (member node))) →
      f (tup [unary (4^depth),P.rosterRequest node member]) =
        tup [packetRows (CCZTreeNode.placePackets placed P.place),cczOriginWords before after placed] := by
  obtain ⟨rows,hRows,hr⟩ := cczRosterPacketRows_polytime plan
  obtain ⟨ids,hIds,hi⟩ := cczAuxKeyIds_polytime plan
  choose outer hOuter hO using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let get (j : Fin 4) := field j ∘ outer 1
  have hGet (j : Fin 4) : PolyTimeComputable (get j) := (hField j).comp (hOuter 1)
  let args (w : Str) := tup [get 0 w,outer 0 w,get 2 w]
  have hArgs : PolyTimeComputable args := by
    apply UnaryTupleArithmetic.tuple_polytime [get 0,outer 0,get 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hGet 0
    · exact hOuter 0
    · exact hGet 2
  refine ⟨fun w => tup [rows (outer 1 w),ids (args w)],(hRows.comp (hOuter 1)).tup2 (hIds.comp hArgs),?_⟩
  intro v depth ambient before after P node member placed hPlace
  let q := P.rosterRequest node member
  let w := tup [unary (4^depth),q]
  let a : Fin 4 → Str := ![unary (CCZGlobalPreparationLayout.firstNodeJob before node),unary (3*7^v),
    cczPublicMemberWord (member node),tup P.roster]
  have hQ : outer 1 w = q := hO 1 ![unary (4^depth),q]
  have hAt (j : Fin 4) : get j w = a j := by
    change field j (outer 1 w) = _
    rw [hQ]
    exact hF j a
  have hArgs' : args w = tup [unary (CCZGlobalPreparationLayout.firstNodeJob before node),unary (4^depth),
      cczPublicMemberWord (member node)] := by
    change tup [get 0 w,outer 0 w,get 2 w] = _
    rw [show get 0 w = unary (CCZGlobalPreparationLayout.firstNodeJob before node) from hAt 0,
      show outer 0 w = unary (4^depth) from hO 0 ![unary (4^depth),q],
      show get 2 w = cczPublicMemberWord (member node) from hAt 2]
  have hR : rows q = packetRows (CCZTreeNode.placePackets placed P.place) := by
    unfold q CCZGlobalPreparationLayout.rosterRequest
    rw [hr (P.nodeRoster node) (member node)]
    unfold packetRows
    apply congrArg tup
    apply congrArg List.ofFn
    funext r
    apply congrArg wireList
    apply congrArg List.ofFn
    funext j
    change (P.nodeRoster node).wire ((plan r).selected (member node)) j = P.place (placed r,j)
    rw [P.nodeRoster_wire,hPlace]
  have hI : ids (args w) = cczOriginWords before after placed := by
    rw [hArgs',hi]
    unfold cczOriginWords
    apply congrArg tup
    apply congrArg List.ofFn
    funext r
    rw [hPlace]
    rfl
  change tup [rows (outer 1 w),ids (args w)] = _
  rw [hQ,hR,hI]

private theorem staticContext_polytime {reads writes : ℕ}
    (read : Fin reads → CCZPacketChoice) (write : Fin writes → CCZPacketChoice) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth)
    (member : CCZPublicMembers depth) (pr : Fin reads ↪ CCZTreePacket depth) (pw : Fin writes ↪ CCZTreePacket depth),
      (∀ r, pr r = .inr (node,(read r).selected (member node))) →
      (∀ r, pw r = .inr (node,(write r).selected (member node))) →
      f (tup [unary (4^depth),P.rosterRequest node member]) = P.packetContext pr pw := by
  obtain ⟨r,hr,hR⟩ := auxRoleTable_polytime read
  obtain ⟨w,hw,hW⟩ := auxRoleTable_polytime write
  refine ⟨fun q => r q ++ w q,hr.append hw,?_⟩
  intro v depth ambient before after P node member pr pw hpr hpw
  let q := tup [unary (4^depth),P.rosterRequest node member]
  change r q ++ w q = _
  have hRead := hR P node member pr hpr
  have hWrite := hW P node member pw hpw
  change r q = _ at hRead
  change w q = _ at hWrite
  rw [hRead,hWrite]
  unfold CCZGlobalPreparationLayout.packetContext
  simp only [tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]

private theorem encoderChoice_global {depth : ℕ} (node : CCZTreeNode depth)
    (member : CCZPublicMembers depth) (r : Fin 42) :
    cczEncoderPacket node r = .inr (node,(cczEncoderPacketChoice r).selected (member node)) := by
  change (Sum.inr (node,(cczEncoderPacketChoice r).ifFalse) : CCZTreePacket depth) = _
  unfold cczEncoderPacketChoice
  rw [fixed_choice]
  rfl

/-- The encoder reads and updates the same 42 originally prepared
outer-code packets. -/
theorem cczEncoderPlacedContext_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth) (member : CCZPublicMembers depth),
      f (tup [unary (4^depth),P.rosterRequest node member]) = P.packetContext (cczEncoderPacket node) (cczEncoderPacket node) := by
  obtain ⟨f,hf,h⟩ := staticContext_polytime cczEncoderPacketChoice cczEncoderPacketChoice
  exact ⟨f,hf,fun P node member => h P node member _ _ (encoderChoice_global node member) (encoderChoice_global node member)⟩

/-- Syndrome processing reads 78 packets and updates only the 42
remaining data packets in the inverse-decoder layout. -/
theorem cczSyndromePlacedContext_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth) (member : CCZPublicMembers depth),
      f (tup [unary (4^depth),P.rosterRequest node member]) =
        P.packetContext (node.syndromePacket member) (node.decoderInputPacket member) := by
  obtain ⟨f,hf,h⟩ := staticContext_polytime cczSyndromePacketChoice cczDecoderPacketChoice
  exact ⟨f,hf,fun P node member => h P node member _ _ (cczSyndromePacketChoice_placed node member)
    (cczDecoderPacketChoice_placed node member)⟩

/-- The inverse decoder reads and updates the same remaining data
packets; it does not move any physical address. -/
theorem cczDecoderPlacedContext_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth) (member : CCZPublicMembers depth),
      f (tup [unary (4^depth),P.rosterRequest node member]) =
        P.packetContext (node.decoderInputPacket member) (node.decoderInputPacket member) := by
  obtain ⟨f,hf,h⟩ := staticContext_polytime cczDecoderPacketChoice cczDecoderPacketChoice
  exact ⟨f,hf,fun P node member => h P node member _ _ (cczDecoderPacketChoice_placed node member)
    (cczDecoderPacketChoice_placed node member)⟩

/-- The decoder H key pullback has the two actual Bell inputs followed
by its original second endpoint, whose frame receives the update. -/
def cczDecoderHKeyChoice (g : Fin 11) : Fin 3 → CCZPacketChoice :=
  Fin.append (cczDecoderBellPacketChoice g) (fun _ : Fin 1 => CCZPacketChoice.fixed (CCZNodeAuxPacket.decoderH g 1))

private theorem decoderHRecipient_ne (member : Fin 14 → Fin 3 → Bool) (g : Fin 11) (r : Fin 2) :
    (cczDecoderBellPacketChoice g r).selected member ≠ CCZNodeAuxPacket.decoderH g 1 := by
  fin_cases r
  · change (cczDecoderBellPacketChoice g 0).selected member ≠ _
    rw [cczDecoderBellPacketChoice_data]
    let a := decoderHadamardWire g
    change CCZNodeAuxPacket.useOutput (member a.2) a.2 a.1 ≠ _
    generalize h : a.1 = r
    fin_cases r
    · intro eq; cases eq
    · intro eq; cases eq
    · exact CCZNodeAuxPacket.useH_ne_decoderH a.2 3 g 1 1
  · change (cczDecoderBellPacketChoice g 1).selected member ≠ _
    rw [cczDecoderBellPacketChoice_first]
    intro he
    have h : (0 : Fin 2) = 1 := by
      exact congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj he))))
    exact (by decide : (0 : Fin 2) ≠ 1) h

def cczDecoderHKeyPacket {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (g : Fin 11) : Fin 3 ↪ CCZTreePacket depth where
  toFun r := .inr (node,(cczDecoderHKeyChoice g r).selected (member node))
  inj' := by
    let E : Fin 2 ⊕ Fin 1 ≃ Fin 3 := finSumFinEquiv
    have hb (r : Fin 2) : Sum.inr (node,(cczDecoderHKeyChoice g (E (.inl r))).selected (member node)) =
        (cczDecoderBellPacket node member g) r := by
      change Sum.inr (node,(Fin.append (cczDecoderBellPacketChoice g)
        (fun _ : Fin 1 => CCZPacketChoice.fixed (CCZNodeAuxPacket.decoderH g 1)) (r.castAdd 1)).selected (member node)) = _
      rw [Fin.append_left]
      rfl
    have ht (r : Fin 1) : (cczDecoderHKeyChoice g (E (.inr r))).selected (member node) = CCZNodeAuxPacket.decoderH g 1 := by
      change (Fin.append (cczDecoderBellPacketChoice g) (fun _ : Fin 1 => CCZPacketChoice.fixed
        (CCZNodeAuxPacket.decoderH g 1)) (r.natAdd 2)).selected (member node) = _
      rw [Fin.append_right,fixed_choice]
    intro a b h
    obtain ⟨a,rfl⟩ := E.surjective a
    obtain ⟨b,rfl⟩ := E.surjective b
    apply congrArg E
    change (Sum.inr (node,(cczDecoderHKeyChoice g (E a)).selected (member node)) : CCZTreePacket depth) =
      Sum.inr (node,(cczDecoderHKeyChoice g (E b)).selected (member node)) at h
    rcases a with a | a <;> rcases b with b | b
    · rw [hb,hb] at h
      exact congrArg Sum.inl ((cczDecoderBellPacket node member g).injective h)
    · have he := congrArg Prod.snd (Sum.inr.inj h)
      rw [ht] at he
      change (Fin.append (cczDecoderBellPacketChoice g) _ (a.castAdd 1)).selected (member node) = _ at he
      rw [Fin.append_left] at he
      exact (decoderHRecipient_ne (member node) g a he).elim
    · have he := congrArg Prod.snd (Sum.inr.inj h.symm)
      rw [ht] at he
      change (Fin.append (cczDecoderBellPacketChoice g) _ (b.castAdd 1)).selected (member node) = _ at he
      rw [Fin.append_left] at he
      exact (decoderHRecipient_ne (member node) g b he).elim
    · exact congrArg Sum.inr (Subsingleton.elim a b)

def cczDecoderHRecipient {depth : ℕ} (node : CCZTreeNode depth) (g : Fin 11) : Fin 1 ↪ CCZTreePacket depth :=
  ⟨fun _ => .inr (node,CCZNodeAuxPacket.decoderH g 1),fun a b _ => Subsingleton.elim a b⟩

theorem cczDecoderHPlacedContext_polytime (g : Fin 11) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth) (member : CCZPublicMembers depth),
      f (tup [unary (4^depth),P.rosterRequest node member]) =
        P.packetContext (cczDecoderHKeyPacket node member g) (cczDecoderHRecipient node g) := by
  obtain ⟨f,hf,h⟩ := staticContext_polytime (cczDecoderHKeyChoice g)
    (fun _ : Fin 1 => CCZPacketChoice.fixed (CCZNodeAuxPacket.decoderH g 1))
  refine ⟨f,hf,fun P node member => h P node member _ _ (fun _ => rfl) ?_⟩
  intro r
  rw [fixed_choice]
  rfl

end QSampVerif.TriorthogonalCCZ
