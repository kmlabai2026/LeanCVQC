import Theorems.Lem_QSampVerif_CCZNativePlacedUseOrder
import Theorems.Lem_QSampVerif_CCZNativePlacedNodeFresh

set_option autoImplicit false
set_option maxRecDepth 5700
set_option maxHeartbeats 2600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped BigOperators

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)

/-- Sampled original syndrome checks, unopened decoder pairs, and the
remaining unchanged amplitudes through the fourteen CCZ invocations. -/
noncomputable def nodeUnopenedResourceColumn (π : Equiv.Perm (Positions v))
    (syndromeKeys : RegisterKeys v 78) (decoderKeys : DecoderPairKeys v) (η : QState ambient) (x : Qubits ambient) : ℂ :=
  P.placedSyndromeFreshColumn node member π syndromeKeys x *
    P.decoderFutureAmplitude node π decoderKeys 0 x * η x

private theorem nodeUnopenedResourceColumn_replace (π : Equiv.Perm (Positions v))
    (syndromeKeys : RegisterKeys v 78) (decoderKeys : DecoderPairKeys v) (η : QState ambient)
    (hη : ∀ i x a, η (P.replaceUseBank node member i x a) = η x) (i : Fin 14) (x : Qubits ambient)
    (a : RegisterBasis v (Fintype.card UseBankPacket)) :
    P.nodeUnopenedResourceColumn node member π syndromeKeys decoderKeys η (P.replaceUseBank node member i x a) =
      P.nodeUnopenedResourceColumn node member π syndromeKeys decoderKeys η x := by
  unfold nodeUnopenedResourceColumn
  rw [P.placedSyndromeFreshColumn_replaceUseBank node member π syndromeKeys i x a,
    P.decoderFutureAmplitude_replaceUseBank node member π decoderKeys i x a,hη i x a]

/-- The actual universal-member-order node output, including all original
injection, syndrome, and decoder commands, evaluated on the independently
loaded honest authenticated resource product. -/
theorem projectPlacedNodeFromEncoded_honestOrdered
    (π : Equiv.Perm (Positions v)) (beforeKeys : RegisterKeys v 42) (syndromeKeys : RegisterKeys v 78)
    (decoderKeys : DecoderPairKeys v) (pads : Fin 14 → OriginalUsePads v) (b : Fin 14 → UseDecodedRecord)
    (useRaw : Fin 14 → UseBankReports v) (syndromeRaw : SyndromeRegisters (Report v)) (decoderRaw : Fin 11 → BellRecord v)
    (order : Fin 14 → Fin 3 → Bool) (extra : Fin 14 → (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ)
    (η : QState ambient) (hη : ∀ j x a, η (P.replaceUseBank node member j x a) = η x)
    (hDecode : ∀ j, decodeNativeUse split tr π (originalNativeUseAux (pads j)) (originalNativeUseKeys (pads j))
        (useBankRawRecord (useRaw j)) = some (b j))
    (hMember : ∀ j, member node j = orderedNativeUseMembers (useDecodedBit (b j).2.2) (order j))
    (hInput : ∀ j (r : Fin 3), nativeUseBoundaryWorkingKeys split tr π (pads j) (b j) 0 (r.natAdd 3) =
      beforeKeys (transversalAddress j r))
    (hOutput : ∀ j (r : Fin 3), nativeUseBoundaryWorkingKeys split tr π (pads j) (b j) 10 r =
      syndromeDataKeys syndromeKeys (transversalAddress j r))
    (discarded : P.NativeNodeMemory node member → ℂ)
    (hDiscarded : ∀ x, P.useBankProduct node member
      (fun j => orderedCCZGainColumn split tr j π (pads j) (b j) (useRaw j) (order j) (extra j)) η x =
        discarded (P.nodeMemoryWord node member x))
    (final : RegisterKeys v 42) (c : ℂ)
    (hAccepted : decoderFramePrefix π decoderKeys decoderRaw
      (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys syndromeKeys))) 11 = some (final,c)) :
    let resource (j : Fin 14) := orderedCCZResourceColumn split tr j π (pads j) (b j) (order j) (extra j)
    let place := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
    let input : QState ambient := fun x => encodeRegister v 42 π beforeKeys (fun a (_ : Unit) => outerEncodedPlus a)
      (ambientPacketBasis place x).1 () *
        P.useBankProduct node member resource (P.nodeUnopenedResourceColumn node member π syndromeKeys decoderKeys η) x
    let state := P.projectPlacedNodeFromEncoded node member split tr useRaw syndromeRaw decoderRaw input
    let coeff := referenceSyndromeAmplitude v π (syndromeReportKeys (runSyndromeKeys syndromeKeys)) (zeroSyndromePads v) syndromeRaw
    ∃ outside : (OutsideSelection firstCandidateAddress → Report v) → ℂ,
      (∑ o, ‖outside o‖ ^ 2) = 1 ∧
      ∀ x : Qubits ambient, P.syndromeBasisReport node member x = syndromeRaw →
        (∀ g, P.decoderBasisBellReport node member g x = decoderRaw g) →
        let kept := fun j : Fin 3 => P.decoderPacketReport x (node.retainedPacket member j)
        let rest := (selectedRegister firstCandidateAddress (Report v) (P.decoderWorkingReport node member 11 x)).2
        state x = c * ((authenticatedMagicColumn π (final ∘ firstCandidateAddress) kept *
          (discarded (P.nodeMemoryWord node member x) * coeff)) * outside rest) := by
  intro resource place input state coeff
  let gain (j : Fin 14) := orderedCCZGainColumn split tr j π (pads j) (b j) (useRaw j) (order j) (extra j)
  let resources := P.nodeUnopenedResourceColumn node member π syndromeKeys decoderKeys η
  have hBranch : ∀ j d, useBankBranch node member split tr useRaw j (useBankEncodedInput π beforeKeys resource j d) =
      useBankEncodedOutput node member π (syndromeDataKeys syndromeKeys) gain j d := by
    intro j d
    exact useBankBranch_literalOrderedColumn node member split tr j π (pads j) (b j) useRaw d beforeKeys
      (syndromeDataKeys syndromeKeys) resource gain (order j) (extra j) (hDecode j) (hMember j) (hInput j) (hOutput j) rfl rfl
  have hSpectate := P.nodeUnopenedResourceColumn_replace node member π syndromeKeys decoderKeys η hη
  have hLoaded (x : Qubits ambient) :
      phasedOuterCipher π (syndromeDataKeys syndromeKeys) (P.decoderWorkingReport node member 0 x) *
        P.useBankProduct node member gain resources x =
        P.honestSyndromeDecoderInput node member (P.nodeMemoryWord node member) π syndromeKeys decoderKeys discarded x := by
    rw [P.honestSyndromeDecoderInput_loadedProduct node member (P.nodeMemoryWord node member) π syndromeKeys decoderKeys discarded x
      (P.nodeMemoryWord_syndrome node member x)]
    have hD := hDiscarded x
    change P.useBankProduct node member gain η x = _ at hD
    rw [← hD]
    unfold resources useBankProduct nodeUnopenedResourceColumn
    ac_rfl
  exact P.projectPlacedNodeFromEncoded_retained node member split tr π beforeKeys syndromeKeys decoderKeys
    useRaw syndromeRaw decoderRaw resource gain resources hSpectate hBranch (P.nodeMemoryWord node member) discarded
    hLoaded (P.nodeMemoryWord_syndrome node member) (P.nodeMemoryWord_outer node member) (P.nodeMemoryWord_bell node member)
    final c hAccepted

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
