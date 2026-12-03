import Theorems.Lem_QSampVerif_CCZNativePlacedNodeHonestOrder
import Theorems.Lem_QSampVerif_CCZNativePlacedNodeGainMemory

set_option autoImplicit false
set_option maxRecDepth 5800
set_option maxHeartbeats 2750000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped BigOperators

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)

/-- All 154 commands of one original distillation node, retaining the
complete physical raw history. -/
noncomputable def projectPlacedNode (useRaw : Fin 14 → UseBankReports v)
    (syndromeRaw : SyndromeRegisters (Report v)) (decoderRaw : Fin 11 → BellRecord v)
    (input : QState ambient) : QState ambient :=
  let first := P.roundEval split tr node member (⟨0,by decide⟩ : Fin cczDistillationNodeRounds)
  P.projectPlacedNodeFromEncoded node member split tr useRaw syndromeRaw decoderRaw (@runLayered ambient first.circ input)

/-- Original per-node resource product, with the independent syndrome
checks and unopened decoder pairs in their physical initial slots. -/
noncomputable def honestOrderedNodeResources (π : Equiv.Perm (Positions v))
    (syndromeKeys : RegisterKeys v 78) (decoderKeys : DecoderPairKeys v)
    (pads : Fin 14 → OriginalUsePads v) (b : Fin 14 → UseDecodedRecord) (order : Fin 14 → Fin 3 → Bool)
    (extra : Fin 14 → (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ)
    (outside : P.NativeNodeMemory node member → ℂ) : QState ambient :=
  P.useBankProduct node member (fun j => orderedCCZResourceColumn split tr j π (pads j) (b j) (order j) (extra j))
    (P.nodeUnopenedResourceColumn node member π syndromeKeys decoderKeys (fun y => outside (P.nodeMemoryWord node member y)))

/-- The complete original honest node, including the native outer encoder
and the original private member orders, leaves the intended authenticated
CCZ magic on its three retained packet wires. -/
theorem projectPlacedNode_honestOrdered
    (π : Equiv.Perm (Positions v)) (initialKeys : RegisterKeys v 42) (syndromeKeys : RegisterKeys v 78)
    (decoderKeys : DecoderPairKeys v) (pads : Fin 14 → OriginalUsePads v) (b : Fin 14 → UseDecodedRecord)
    (useRaw : Fin 14 → UseBankReports v) (syndromeRaw : SyndromeRegisters (Report v)) (decoderRaw : Fin 11 → BellRecord v)
    (order : Fin 14 → Fin 3 → Bool) (extra : Fin 14 → (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ)
    (outside : P.NativeNodeMemory node member → ℂ)
    (hOuter : ∀ x, let q := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
      let resources := P.honestOrderedNodeResources node member split tr π syndromeKeys decoderKeys pads b order extra outside
      resources ((ambientPacketBasis q).symm (0,(ambientPacketBasis q x).2)) = resources x)
    (hOutside : ∀ j x a, outside (P.nodeMemoryWord node member (P.replaceUseBank node member j x a)) =
      outside (P.nodeMemoryWord node member x))
    (hDecode : ∀ j, decodeNativeUse split tr π (originalNativeUseAux (pads j)) (originalNativeUseKeys (pads j))
      (useBankRawRecord (useRaw j)) = some (b j))
    (hMember : ∀ j, member node j = orderedNativeUseMembers (useDecodedBit (b j).2.2) (order j))
    (hInput : ∀ j (r : Fin 3), nativeUseBoundaryWorkingKeys split tr π (pads j) (b j) 0 (r.natAdd 3) =
      runThreeBlockCnotKeys outerEncoderGates initialKeys (transversalAddress j r))
    (hOutput : ∀ j (r : Fin 3), nativeUseBoundaryWorkingKeys split tr π (pads j) (b j) 10 r =
      syndromeDataKeys syndromeKeys (transversalAddress j r))
    (final : RegisterKeys v 42) (c : ℂ)
    (hAccepted : decoderFramePrefix π decoderKeys decoderRaw
      (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys syndromeKeys))) 11 = some (final,c)) :
    let q := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
    let resources := P.honestOrderedNodeResources node member split tr π syndromeKeys decoderKeys pads b order extra outside
    let initial : QState ambient := fun x => encodeRegister v 42 π initialKeys
      (fun a (_ : Unit) => initializeThreeOuterBlocks (fun _ : Unit => 1) (transversalBasis a) ())
      (ambientPacketBasis q x).1 () * resources x
    let state := P.projectPlacedNode node member split tr useRaw syndromeRaw decoderRaw initial
    let discarded := P.orderedNodeDiscardedAmplitude node member split tr π pads b useRaw order extra outside
    let coeff := referenceSyndromeAmplitude v π (syndromeReportKeys (runSyndromeKeys syndromeKeys)) (zeroSyndromePads v) syndromeRaw
    ∃ restAmp : (OutsideSelection firstCandidateAddress → Report v) → ℂ,
      (∑ o, ‖restAmp o‖ ^ 2) = 1 ∧
      ∀ x : Qubits ambient, P.syndromeBasisReport node member x = syndromeRaw →
        (∀ g, P.decoderBasisBellReport node member g x = decoderRaw g) →
        let kept := fun j : Fin 3 => P.decoderPacketReport x (node.retainedPacket member j)
        let rest := (selectedRegister firstCandidateAddress (Report v) (P.decoderWorkingReport node member 11 x)).2
        state x = c * ((authenticatedMagicColumn π (final ∘ firstCandidateAddress) kept *
          (discarded (P.nodeMemoryWord node member x) * coeff)) * restAmp rest) := by
  intro q resources initial state discarded coeff
  have hEnc := P.outerEncoder_originalResourceProduct node π initialKeys resources hOuter
  change @runLayered ambient (nativeOuterEncoderEval q).circ initial =
    (fun x => encodeRegister v 42 π (runThreeBlockCnotKeys outerEncoderGates initialKeys)
      (fun a (_ : Unit) => outerEncodedPlus a) (ambientPacketBasis q x).1 () * resources x) at hEnc
  unfold state projectPlacedNode
  let zero : Fin cczDistillationNodeRounds := ⟨0,by decide⟩
  have hFirst : P.roundEval split tr node member zero = nativeOuterEncoderEval q := rfl
  have hCirc : ((P.roundEval split tr node member zero).circ : Layered ambient) =
      (nativeOuterEncoderEval q).circ :=
    congrArg Prod.fst (EvalCircuit.restrictWires_congr (show (P.roundEval split tr node member zero).N = ambient from rfl)
      (show (nativeOuterEncoderEval q).N = ambient from rfl) hFirst)
  dsimp only
  rw [hCirc,hEnc]
  exact P.projectPlacedNodeFromEncoded_honestOrdered node member split tr π (runThreeBlockCnotKeys outerEncoderGates initialKeys)
    syndromeKeys decoderKeys pads b useRaw syndromeRaw decoderRaw order extra (fun y => outside (P.nodeMemoryWord node member y))
    hOutside hDecode hMember hInput hOutput discarded
    (fun x => (P.orderedNodeDiscardedAmplitude_apply node member split tr π pads b useRaw order extra outside hMember x).symm)
    final c hAccepted

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
