import Theorems.Lem_QSampVerif_CCZNativePlacedNodeRetired
import Theorems.Lem_QSampVerif_CCZNativeLocalTerminalRecord

set_option autoImplicit false
set_option maxRecDepth 5600
set_option maxHeartbeats 2400000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped BigOperators Classical

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev BankBasis (v : ℕ) := RegisterBasis v (Fintype.card UseBankPacket)

/-- Recover the complete retired invocation chart from the preserved
original node reference. The three still-live packets are supplied zeros
only for this reference representative. -/
noncomputable def nodeMemoryBankBasis (i : Fin 14) (m : P.NativeNodeMemory node member) : BankBasis v :=
  fun j =>
    let a := useBankPacketIndex.symm j
    if h : ∀ r, a ≠ useBankOutputSlot node member i r then P.nodeMemoryRetiredPacket node member i a h m else 0

theorem nodeMemoryBankBasis_retired (i : Fin 14) (a : UseBankPacket) (h : ∀ r, a ≠ useBankOutputSlot node member i r)
    (x : Qubits ambient) :
    P.nodeMemoryBankBasis node member i (P.nodeMemoryWord node member x) (useBankPacketIndex a) =
      (ambientPacketBasis (P.useBankPlace node member i) x).1 (useBankPacketIndex a) := by
  unfold nodeMemoryBankBasis
  rw [Equiv.symm_apply_apply,dif_pos h]
  exact P.nodeMemoryRetiredPacket_apply node member i a h x

private theorem ordered_nonworking (i : Fin 14) (chosen order : Fin 3 → Bool)
    (hMember : member node i = orderedNativeUseMembers chosen order) (a : UseBankPacket)
    (ha : ∀ r : Fin 3, a ≠ useBankWorkingRole chosen 10 r) (r : Fin 3) :
    nativeUseMemberPacketPerm order a ≠ useBankOutputSlot node member i r := by
  intro he
  have hr := nativeUseMemberPerm_working_final chosen order r
  have h' : nativeUseMemberPacketPerm order (useBankWorkingRole chosen 10 r) =
      useBankWorkingRole (orderedNativeUseMembers chosen order) 10 r :=
    useBankPacketIndex.injective ((nativeUseMemberPerm_packet order _).symm.trans hr)
  unfold useBankOutputSlot at he
  rw [hMember,← h'] at he
  exact ha r ((nativeUseMemberPacketPerm order).injective he)

private theorem nodeMemoryBankBasis_ordered_nonworking (i : Fin 14) (chosen order : Fin 3 → Bool)
    (hMember : member node i = orderedNativeUseMembers chosen order) (a : UseBankPacket)
    (ha : ∀ r : Fin 3, a ≠ useBankWorkingRole chosen 10 r) (x : Qubits ambient) :
    (P.nodeMemoryBankBasis node member i (P.nodeMemoryWord node member x) ∘ nativeUseMemberPerm order) (useBankPacketIndex a) =
      ((ambientPacketBasis (P.useBankPlace node member i) x).1 ∘ nativeUseMemberPerm order) (useBankPacketIndex a) := by
  simp only [Function.comp_apply,nativeUseMemberPerm_packet]
  exact P.nodeMemoryBankBasis_retired node member i (nativeUseMemberPacketPerm order a)
    (ordered_nonworking node member i chosen order hMember a ha) x

/-- Every accepted original invocation coefficient is a function of the
node's unchanged reference after the use layer. The raw, lower and
unselected slots are all physically retired before syndrome processing. -/
theorem orderedCCZGainColumn_nodeMemory (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (raw : UseBankReports v) (order : Fin 3 → Bool) (extra : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ)
    (hMember : member node i = orderedNativeUseMembers (useDecodedBit b.2.2) order) (x : Qubits ambient) :
    orderedCCZGainColumn split tr i π p b raw order extra
      (P.nodeMemoryBankBasis node member i (P.nodeMemoryWord node member x)) =
    orderedCCZGainColumn split tr i π p b raw order extra (ambientPacketBasis (P.useBankPlace node member i) x).1 := by
  let chosen := useDecodedBit b.2.2
  let Left := P.nodeMemoryBankBasis node member i (P.nodeMemoryWord node member x) ∘ nativeUseMemberPerm order
  let Right := (ambientPacketBasis (P.useBankPlace node member i) x).1 ∘ nativeUseMemberPerm order
  have hSlot (a : UseBankPacket) (ha : ∀ r : Fin 3, a ≠ useBankWorkingRole chosen 10 r) :
      Left (useBankPacketIndex a) = Right (useBankPacketIndex a) :=
    P.nodeMemoryBankBasis_ordered_nonworking node member i chosen order hMember a ha x
  have hRaw : literalLocalUseReports split tr chosen i Left = literalLocalUseReports split tr chosen i Right := by
    funext s r
    change Left (useBankPacketIndex (nativeLocalUseRole split tr chosen i s ((cczUseReadWord s).get r))) = _
    exact hSlot _ (terminalRaw_ne_work split tr chosen i ⟨s,r⟩)
  have hLower : useBankLowerReport chosen Left = useBankLowerReport chosen Right := by
    funext g r
    exact hSlot _ (fun j => (terminalWork_ne_lower chosen j (g,r)).symm)
  have hInactive : literalUseInactiveBankBasis chosen Left = literalUseInactiveBankBasis chosen Right := by
    funext g e
    change Left (useBankPacketIndex (terminalInactiveSlot chosen (g,e))) = _
    exact hSlot _ (fun j => (terminalWork_ne_inactive chosen j (g,e)).symm)
  unfold orderedCCZGainColumn
  change (if literalLocalUseReports split tr chosen i Left = raw then
    nativeAcceptedCoeff split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord raw)
      (useBankLowerReport chosen Left) * extra (literalUseInactiveBankBasis chosen Left) else 0) =
    (if literalLocalUseReports split tr chosen i Right = raw then
      nativeAcceptedCoeff split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord raw)
        (useBankLowerReport chosen Right) * extra (literalUseInactiveBankBasis chosen Right) else 0)
  rw [hRaw,hLower,hInactive]

/-- Original discarded amplitude after all fourteen honest invocations.
It is defined solely on the unchanged physical reference of the node. -/
noncomputable def orderedNodeDiscardedAmplitude (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (pads : Fin 14 → OriginalUsePads v) (b : Fin 14 → UseDecodedRecord)
    (raw : Fin 14 → UseBankReports v) (order : Fin 14 → Fin 3 → Bool)
    (extra : Fin 14 → (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ)
    (outside : P.NativeNodeMemory node member → ℂ) (m : P.NativeNodeMemory node member) : ℂ :=
  (∏ i, orderedCCZGainColumn split tr i π (pads i) (b i) (raw i) (order i) (extra i)
    (P.nodeMemoryBankBasis node member i m)) * outside m

theorem orderedNodeDiscardedAmplitude_apply (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (pads : Fin 14 → OriginalUsePads v) (b : Fin 14 → UseDecodedRecord)
    (raw : Fin 14 → UseBankReports v) (order : Fin 14 → Fin 3 → Bool)
    (extra : Fin 14 → (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ)
    (outside : P.NativeNodeMemory node member → ℂ)
    (hMember : ∀ i, member node i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (order i)) (x : Qubits ambient) :
    P.orderedNodeDiscardedAmplitude node member split tr π pads b raw order extra outside (P.nodeMemoryWord node member x) =
      P.useBankProduct node member
        (fun i => orderedCCZGainColumn split tr i π (pads i) (b i) (raw i) (order i) (extra i))
          (fun y => outside (P.nodeMemoryWord node member y)) x := by
  unfold orderedNodeDiscardedAmplitude useBankProduct
  apply congrArg (fun a : ℂ => a * outside (P.nodeMemoryWord node member x))
  apply Finset.prod_congr rfl
  intro i _
  exact P.orderedCCZGainColumn_nodeMemory node member split tr i π (pads i) (b i) (raw i) (order i) (extra i) (hMember i) x

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
