import Theorems.Lem_QSampVerif_CCZNativeLocalInitial
import Theorems.Lem_QSampVerif_CCZNativeLocalWorkingChart
import Theorems.Lem_QSampVerif_CCZNativeHonestResourceTail
import Theorems.Lem_QSampVerif_GadgetDistilledSupply
import Theorems.Lem_QSampVerif_CCZNativeTreeRosterPads
import Theorems.Lem_QSampVerif_ProtocolTargetCCZOriginalPads
import Theorems.Lem_QSampVerif_ProtocolTargetCCZLocalBank
import Theorems.Lem_QSampVerif_CCZNativeUseMemberOrder
import Theorems.Lem_QSampVerif_ProtocolTargetCCZSpectators

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation GardenHose PauliBinary
open scoped BigOperators Classical

/-- In the logically ordered target bank, the two resource members use
their logical labels. Under the original placement these are physically
masked by the three private ordering bits. -/
def targetUseMemberPacket (g : Fin 3) (member : Bool) (p : GadgetMemberEndpoint 2) : UseBankPacket :=
  .inr (.inr (.inl (g,((member,p.1),p.2))))

def targetUseLowerPacket (g : Fin 3) (p : Fin 2) : UseBankPacket :=
  .inr (.inr (.inr (g,p)))

def targetUseControlledPacket (selected : Fin 3 → Bool) (g : Fin 3) :
    GadgetMemberEndpoint 2 ⊕ Fin 2 → UseBankPacket :=
  Sum.elim (targetUseMemberPacket g (selected g)) (targetUseLowerPacket g)

/-- Every input position in the initialized controlled resource is the
same original packet as the native read role or its lower dummy. -/
theorem targetUseControlledBasis_reindex {A : Type*}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (i : Fin 14) (g : Fin 3) (a : Fin (Fintype.card UseBankPacket) → A) :
    controlledResourceReindex split tracks
      (fun j => a (nativeLocalUseWires split tracks selected i (cczUseControlCut g) (cczUseControlledRoleIndex g j.val)))
      (fun j => a (useBankPacketIndex (targetUseMemberPacket g (selected g) ((false,tracks j),1)))) =
    a ∘ useBankPacketIndex ∘ targetUseControlledPacket selected g := by
  let e := controlledResourceEndpointEquiv split tracks
  funext p
  obtain ⟨u,rfl⟩ := e.surjective p
  unfold controlledResourceReindex e
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  rcases u with s | r
  · change a (useBankPacketIndex (nativeLocalUseRole split tracks selected i (cczUseControlCut g)
      (cczUseControlledRoleIndex g s.val))) = _
    rw [nativeLocalUseRole_controlled,nativeControlledResourceRole_eq split tracks s]
    have he := (controlledResourceEndpointEquiv_apply split tracks (.inl s)).trans (nativeControlledResourceRole_eq split tracks s)
    rw [Sum.inr.inj he]
    rcases nativeControlledResourceRole split tracks s with p | j <;> rfl
  · rw [show controlledResourceEndpointEquiv split tracks (.inr r) = _ from
      Sum.inr.inj ((controlledResourceEndpointEquiv_apply split tracks (.inr r)).trans (controlledEndpointEquiv_output split tracks r))]
    rfl

/-- Each ordered member column has unit weight for independently chosen
original packet pads. -/
theorem targetUseMemberColumn_weight {v : ℕ} (π : Equiv.Perm (Positions v))
    (pads : GadgetMemberEndpoint 2 → Pad (Positions v)) (c : Bool) :
    (∑ a, ‖indexedCipherColumn π pads (decoratedRoutedMember c 0 1) a‖ ^ 2) = 1 := by
  simp only [indexedCipherColumn_decoratedRoutedMember c (0 : Fin 2) 1 (by decide)]
  let F (a : GadgetMemberBasis v 2) : ℝ := ‖wordGadgetMemberPad (nativeGadgetMemberBasis π (fun e => (pads e).x))
    (nativeGadgetMemberBasis π (fun e => (pads e).z)) (gadgetMemberPhysicalAmplitudes c false ∘ memberTerminalCnot 0 1) a‖ ^ 2
  change (∑ a, F (nativeGadgetBasisEquiv π a)) = 1
  rw [Equiv.sum_comp]
  exact gadgetMemberDecoratedPad_weight (0 : Fin 2) 1 (by decide) c false _ _

noncomputable def targetUseUnusedMembers {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : UseBankPacket → Pad (Positions v)) (chosen : Fin 3 → Bool)
    (a : Fin 3 → GadgetMemberEndpoint 2 → Report v) : ℂ :=
  ∏ g : Fin 3, indexedCipherColumn π (keys ∘ targetUseMemberPacket g (!chosen g)) (decoratedRoutedMember (!chosen g) 0 1) (a g)

/-- The three unopened alternative members are independent normalized
states under their own actual, possibly distinct, physical masks. -/
theorem targetUseUnusedMembers_weight {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : UseBankPacket → Pad (Positions v)) (chosen : Fin 3 → Bool) :
    (∑ a, ‖targetUseUnusedMembers π keys chosen a‖ ^ 2) = 1 := by
  unfold targetUseUnusedMembers
  simp only [norm_prod,← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (g : Fin 3) a =>
    ‖indexedCipherColumn π (keys ∘ targetUseMemberPacket g (!chosen g)) (decoratedRoutedMember (!chosen g) 0 1) a‖ ^ 2)]
  simp only [targetUseMemberColumn_weight,Finset.prod_const_one]

private theorem targetUseLowerColumn {v : ℕ} (π : Equiv.Perm (Positions v)) (p : RegisterKeys v 2) (a : RegisterBasis v 2) :
    indexedCipherColumn π p (fun b => cnotLowerTrack ((bitsEquiv 2).symm b)) a =
      ∏ s : Fin 2, cipherBasis v π (p s) false (a s) := by
  have hz (b : Qubits 2) : (bitsEquiv 2).symm b = 0 ↔ b = fun _ => false := by
    constructor
    · intro h
      exact (bitsEquiv 2).symm.injective (h.trans rfl)
    · rintro rfl
      rfl
  unfold indexedCipherColumn cnotLowerTrack
  simp only [hz,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

/-- The selected auxiliary column is exactly its default original
member ciphertext and the two lower zero packets. -/
theorem targetUseControlledColumn {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (π : Equiv.Perm (Positions v)) (aux : LiteralUseResourceKeys v)
    (keys : UseBankPacket → Pad (Positions v)) (g : Fin 3) (a : RegisterBasis v (Fintype.card UseBankPacket))
    (hKeys : controlledResourceReindex split tracks (packetData (aux.left g) (aux.right g) ∘ Subtype.val) (aux.output g) =
      keys ∘ targetUseControlledPacket selected g) :
    controlledResourceCipher split tracks π (aux.left g) (aux.right g) (aux.output g) (selected g)
      (fun j => a (nativeLocalUseWires split tracks selected i (cczUseControlCut g) (cczUseControlledRoleIndex g j.val)))
      (fun j => a (useBankPacketIndex (targetUseMemberPacket g (selected g) ((false,tracks j),1)))) =
    indexedCipherColumn π (keys ∘ targetUseMemberPacket g (selected g)) (decoratedRoutedMember (selected g) 0 1)
      (a ∘ useBankPacketIndex ∘ targetUseMemberPacket g (selected g)) *
      ∏ s : Fin 2, cipherBasis v π (keys (targetUseLowerPacket g s)) false (a (useBankPacketIndex (targetUseLowerPacket g s))) := by
  rw [controlledResourceCipher_selected_member,targetUseControlledBasis_reindex split tracks selected i g a,hKeys]
  apply congrArg₂ (· * ·)
  · exact (indexedCipherColumn_decoratedRoutedMember (selected g) (0 : Fin 2) 1 (by decide) π
      (keys ∘ targetUseMemberPacket g (selected g)) (a ∘ useBankPacketIndex ∘ targetUseMemberPacket g (selected g))).symm
  · exact targetUseLowerColumn π (keys ∘ targetUseLowerPacket g) (a ∘ useBankPacketIndex ∘ targetUseLowerPacket g)

/-- The physically loaded fourteen-job product is independent of which
three members the target will open. The other three columns remain in
place, with their own normalized ciphertext amplitudes. -/
theorem targetUseAuxiliary_fullProduct {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (π : Equiv.Perm (Positions v)) (aux : LiteralUseResourceKeys v)
    (keys : UseBankPacket → Pad (Positions v)) (a : RegisterBasis v (Fintype.card UseBankPacket))
    (hH : ∀ g j, aux.hadamard g j = keys (.inr (.inl (g,j))))
    (hKeys : ∀ g, controlledResourceReindex split tracks (packetData (aux.left g) (aux.right g) ∘ Subtype.val) (aux.output g) =
      keys ∘ targetUseControlledPacket selected g) :
    literalLocalUseResourceTail split tracks selected i π aux 0 a *
      targetUseUnusedMembers π keys selected (literalUseInactiveBankBasis selected a) =
      (∏ g : Fin 4, encryptedHadamardResource v π (keys (.inr (.inl (g,0)))) (keys (.inr (.inl (g,1))))
        (a (useBankPacketIndex (.inr (.inl (g,0))))) (a (useBankPacketIndex (.inr (.inl (g,1)))))) *
      ∏ g : Fin 3, (∏ member : Bool, indexedCipherColumn π (keys ∘ targetUseMemberPacket g member)
        (decoratedRoutedMember member 0 1) (a ∘ useBankPacketIndex ∘ targetUseMemberPacket g member)) *
        ∏ s : Fin 2, cipherBasis v π (keys (targetUseLowerPacket g s)) false (a (useBankPacketIndex (targetUseLowerPacket g s))) := by
  simp only [literalLocalUseResourceTail,targetUseUnusedMembers,Fin.val_zero,Nat.zero_le,if_true,hH,mul_assoc,← Finset.prod_mul_distrib]
  apply congrArg (fun r => (∏ g : Fin 4, encryptedHadamardResource v π (keys (.inr (.inl (g,0)))) (keys (.inr (.inl (g,1))))
    (a (useBankPacketIndex (.inr (.inl (g,0))))) (a (useBankPacketIndex (.inr (.inl (g,1)))))) * r)
  apply Finset.prod_congr rfl
  intro g _
  have hCtrl := targetUseControlledColumn split tracks selected i π aux keys g a (hKeys g)
  let f (b : Bool) := indexedCipherColumn π (keys ∘ targetUseMemberPacket g b) (decoratedRoutedMember b 0 1)
    (a ∘ useBankPacketIndex ∘ targetUseMemberPacket g b)
  let zeros := ∏ s : Fin 2, cipherBasis v π (keys (targetUseLowerPacket g s)) false (a (useBankPacketIndex (targetUseLowerPacket g s)))
  have hBoth : f (selected g) * f (!selected g) = ∏ b, f b := by
    rw [Fintype.prod_bool]
    cases selected g <;> simp [mul_comm]
  calc
    _ = (f (selected g) * zeros) * f (!selected g) := congrArg (· * f (!selected g)) hCtrl
    _ = (f (selected g) * f (!selected g)) * zeros := mul_right_comm ..
    _ = _ := congrArg (· * zeros) hBoth

end QSampVerif.TriorthogonalCCZ

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection Distillation GardenHose
open scoped BigOperators Classical

/-- Keys in logical member order are obtained from the actual physical
roster by the same relabeling as the native circuit and packet basis. -/
def targetCCZOrderedPadTable {v : ℕ} (keys : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v))
    (order : Fin 3 → Bool) : UseBankPacket → Pad (Positions v) :=
  keys ∘ targetCCZLocalBank ∘ nativeUseMemberPacketPerm order

private theorem targetCCZPackedPads_node {v : ℕ} (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (keys : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) :
    nodeUseOriginalPads tracks selected 0 (keys ∘ Sum.inr ∘ TargetCCZAuxPacket.fromUseAddress) (keys ∘ Sum.inl) =
      targetCCZOriginalUsePads tracks selected keys := by
  have hH (g : Fin 4) (r : Fin 2) : TargetCCZAuxPacket.fromUseAddress (CCZNodeAuxPacket.useH 0 g r) = .hadamard g r :=
    TargetCCZAuxPacket.fromUseAddress_toUseAddress (.hadamard g r)
  apply Prod.ext
  · funext p
    rcases p with r | (g | ⟨g,j⟩)
    · rfl
    · change (padComponents (Positions v)).symm (keys (.inr (TargetCCZAuxPacket.fromUseAddress (CCZNodeAuxPacket.useH 0 g 1)))) = _
      rw [hH]
      rfl
    · rfl
  · apply Prod.ext
    · funext g
      change (padComponents (Positions v)).symm (keys (.inr (TargetCCZAuxPacket.fromUseAddress (CCZNodeAuxPacket.useH 0 g 0)))) = _
      rw [hH]
      rfl
    · rfl

/-- The native target decoder opens exactly the prepared H, selected
decorated member and lower-zero pads after the private member permutation. -/
theorem targetCCZOrderedPadTable_resource {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (chosen order : Fin 3 → Bool)
    (keys : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) (decoded : UseDecodedRecord) :
    let ordered := targetCCZOrderedPadTable keys order
    let original := targetCCZOriginalUsePads tracks (orderedNativeUseMembers chosen order) keys
    let aux := literalUseReplayAux split tracks π original decoded
    (∀ g j, aux.hadamard g j = ordered (.inr (.inl (g,j)))) ∧
    ∀ g, controlledResourceReindex split tracks (packetData (aux.left g) (aux.right g) ∘ Subtype.val) (aux.output g) =
      ordered ∘ targetUseControlledPacket chosen g := by
  intro ordered original aux
  let physical := orderedNativeUseMembers chosen order
  let K : CCZNodeAuxPacket → Pad (Positions v) := keys ∘ Sum.inr ∘ TargetCCZAuxPacket.fromUseAddress
  let incoming : RegisterKeys v 6 := keys ∘ Sum.inl
  have hOriginal : nodeUseOriginalPads tracks physical 0 K incoming = original := targetCCZPackedPads_node tracks physical keys
  constructor
  · intro g j
    have h := nodeUseOriginalPads_hadamard split tracks π physical 0 K incoming decoded g j
    rw [hOriginal] at h
    exact h.trans (congrArg (keys ∘ Sum.inr) (TargetCCZAuxPacket.fromUseAddress_toUseAddress (.hadamard g j)))
  · intro g
    let node := cczTreeRoot (depth := 1) (by decide)
    let member : CCZPublicMembers 1 := fun _ _ => physical
    have h := nodeUseOriginalPads_controlled split tracks π node member 0 K incoming decoded g
    dsimp only [member] at h
    rw [hOriginal] at h
    refine h.trans ?_
    funext p
    rcases p with ⟨⟨a,b,j⟩,s⟩ | r <;> rfl

/-- The full original target resource, excluding the retained magic and
working data. Both physical member columns are present before feedback. -/
noncomputable def targetCCZPreparedAuxColumn {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : UseBankPacket → Pad (Positions v)) (a : RegisterBasis v (Fintype.card UseBankPacket)) : ℂ :=
  (∏ g : Fin 4, encryptedHadamardResource v π (keys (.inr (.inl (g,0)))) (keys (.inr (.inl (g,1))))
    (a (useBankPacketIndex (.inr (.inl (g,0))))) (a (useBankPacketIndex (.inr (.inl (g,1)))))) *
    ∏ g : Fin 3, (∏ member : Bool, indexedCipherColumn π (keys ∘ targetUseMemberPacket g member)
      (decoratedRoutedMember member 0 1) (a ∘ useBankPacketIndex ∘ targetUseMemberPacket g member)) *
      ∏ s : Fin 2, cipherBasis v π (keys (targetUseLowerPacket g s)) false (a (useBankPacketIndex (targetUseLowerPacket g s)))

/-- A single prepared physical state supplies every strict analytic
target report. Its chosen and unopened member factors are obtained from
the same fixed product of the originally keyed resources. -/
theorem targetCCZPreparedInput_of_loaded {v base height logical ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (keys : RegisterKeys v 6) (before : Fin logical × Fin (3*7^v) ↪ Fin ambient)
    (operand : Fin 3 ↪ Fin logical) (old : RegisterKeys v logical) (ψ : QState logical)
    (magic : Fin 3 × Fin (3*7^v) ↪ Fin ambient) (magicKeys : RegisterKeys v 3) :
    let physicalKeys := targetCCZBankKey G fallback (targetCCZInitialKeyState G.incomingPlace keys)
    let ordered := targetCCZOrderedPadTable physicalKeys order
    let bank := orderedNativeUsePlace order (targetCCZLocalBankPlace G.place)
    let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
    (∀ (i : Fin 3) j, G.incomingPlace (E (.inl i),j) = magic (i,j)) →
    (∀ (i : Fin 3) j, G.incomingPlace (E (.inr i),j) = before (operand i,j)) →
    (∀ i, keys (E (.inl i)) = magicKeys i) →
    (∀ i, keys (E (.inr i)) = old (operand i)) →
    ∀ (hOutside : ∀ i : OutsideSelection operand, ∀ j, before (i.val,j) ∉ Set.range bank)
      (history : (TargetCCZOutside bank before → Bool) → ℂ) (φ : QState ambient),
    (∀ x, φ x = authenticatedMagicColumn π magicKeys (ambientPacketBasis magic x).1 *
      encodeRegister v logical π old (fun z (_ : Unit) => ψ z) (ambientPacketBasis before x).1 () *
      (targetCCZPreparedAuxColumn π ordered (ambientPacketBasis bank x).1 * history (fun w => x w.val))) →
    let reference := targetCCZRegisterReference bank before operand hOutside (fun _ => ())
    let input (b : Qubits 3) r := focusSelectedRegister operand π old (fun z (_ : Unit) => ψ z) b (reference r)
    let unused (replies : Reports) := targetUseUnusedMembers π ordered (useDecodedBit replies)
    (∀ replies, ∑ a, ‖unused replies a‖ ^ 2 = 1) ∧
    ∀ (raw : CCZGlobalPreparationLayout.UseBankReports v) (decoded : UseDecodedRecord),
      let chosen := useDecodedBit decoded.2.2
      let original := targetCCZSelectedOriginalPads G fallback tracks (orderedNativeUseMembers chosen order) keys
      let extra (a : Fin 3 → GadgetMemberEndpoint 2 → Report v) (r : AmbientPacketReference bank) :=
        unused decoded.2.2 a * history (fun w => r ⟨w.val,w.2.1⟩)
      φ = ambientPacketState bank (literalLocalCCZInput split tracks chosen 0 π original raw decoded input extra) := by
  intro physicalKeys ordered bank E hMagic hData hMagicKey hDataKey hOutside history φ hLoaded reference input unused
  refine ⟨fun b => targetUseUnusedMembers_weight π ordered (useDecodedBit b),?_⟩
  intro raw decoded chosen original extra
  obtain ⟨hH,hG⟩ := targetCCZOrderedPadTable_resource split tracks π chosen order physicalKeys decoded
  let aux := literalUseReplayAux split tracks π original decoded
  funext x
  have hA := targetCCZWholeRegister_initial G fallback split tracks π order keys raw decoded before operand old (fun z (_ : Unit) => ψ z)
    magic magicKeys hMagic hData hMagicKey hDataKey hOutside (fun _ => ()) extra x
  rw [hLoaded x,hA]
  let a := ambientPacketBasis bank x
  let opened := literalLocalUseResourceTail split tracks chosen 0 π aux 0 a.1
  let active := authenticatedMagicColumn π magicKeys (ambientPacketBasis magic x).1 *
    encodeRegister v logical π old (fun z (_ : Unit) => ψ z) (ambientPacketBasis before x).1 ()
  let unusedHere := unused decoded.2.2 (literalUseInactiveBankBasis chosen a.1)
  let tail := history (fun w => x w.val)
  have hAux : opened * unusedHere = targetCCZPreparedAuxColumn π ordered a.1 :=
    targetUseAuxiliary_fullProduct split tracks chosen 0 π aux ordered a.1 hH hG
  change active * (targetCCZPreparedAuxColumn π ordered a.1 * tail) = active * (opened * (unusedHere * tail))
  rw [← hAux]
  ac_rfl

end QSampVerif
