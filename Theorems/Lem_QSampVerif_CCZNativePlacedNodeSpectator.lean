import Theorems.Lem_QSampVerif_CCZNativePlacedNodeInputSupport

set_option autoImplicit false
set_option maxRecDepth 5600
set_option maxHeartbeats 2000000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped BigOperators

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- Physical spectator coordinates outside the full original node inputs,
including any other pending trees and their auxiliary banks. -/
abbrev NativeNodeSpectator :=
  {j : {j : Fin ambient // j ∉ Set.range (P.syndromePlace node member) ∧
    j ∉ Set.range (P.outerDecoderPlace node member) ∧
    ∀ g, j ∉ Set.range (P.decoderBellPlace node member g)} //
    j.1 ∉ Set.range (CCZTreeNode.placePackets (cczEncoderPacket node) P.place) ∧
    ∀ i, j.1 ∉ Set.range (P.useBankPlace node member i)} → Bool

/-- Restrict the preserved node memory to independently supplied ambient
spectators, leaving the measured and unused invocation coordinates apart. -/
def nodeMemorySpectators (m : P.NativeNodeMemory node member) : P.NativeNodeSpectator node member := fun j => m j.1

theorem nodeMemorySpectators_outer (x : Qubits ambient) :
    P.nodeMemorySpectators node member (P.nodeMemoryWord node member (P.outerEncoderReferenceWord node x)) =
      P.nodeMemorySpectators node member (P.nodeMemoryWord node member x) := by
  funext j
  let q := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
  let y := P.outerEncoderReferenceWord node x
  let a : {a : Fin ambient // a ∉ Set.range q} := ⟨j.1.1,j.2.1⟩
  have hy : ambientPacketBasis q y = (0,(ambientPacketBasis q x).2) := Equiv.apply_symm_apply _ _
  exact (ambientPacketBasis_unused q y a).symm.trans
    ((congrFun (congrArg Prod.snd hy) a).trans (ambientPacketBasis_unused q x a))

theorem nodeMemorySpectators_replace (i : Fin 14) (x : Qubits ambient)
    (a : RegisterBasis v (Fintype.card UseBankPacket)) :
    P.nodeMemorySpectators node member (P.nodeMemoryWord node member (P.replaceUseBank node member i x a)) =
      P.nodeMemorySpectators node member (P.nodeMemoryWord node member x) := by
  funext j
  let q := P.useBankPlace node member i
  let y := P.replaceUseBank node member i x a
  let z : {z : Fin ambient // z ∉ Set.range q} := ⟨j.1.1,j.2.2 i⟩
  have hy : ambientPacketBasis q y = (a,(ambientPacketBasis q x).2) := Equiv.apply_symm_apply _ _
  exact (ambientPacketBasis_unused q y z).symm.trans
    ((congrFun (congrArg Prod.snd hy) z).trans (ambientPacketBasis_unused q x z))

/-- The authenticated output column on the three retained resource
packets, together with the normalized unused decoder columns. -/
def PlacedNodeRetainedOutput (π : Equiv.Perm (Positions v)) (syndromeKeys : RegisterKeys v 78)
    (syndromeRaw : SyndromeRegisters (Report v)) (decoderRaw : Fin 11 → BellRecord v) (final : RegisterKeys v 42)
    (c : ℂ) (discarded : P.NativeNodeMemory node member → ℂ) (state : QState ambient) : Prop :=
  let coeff := referenceSyndromeAmplitude v π (syndromeReportKeys (runSyndromeKeys syndromeKeys)) (zeroSyndromePads v) syndromeRaw
  ∃ restAmp : (OutsideSelection firstCandidateAddress → Report v) → ℂ,
    (∑ o, ‖restAmp o‖ ^ 2) = 1 ∧
    ∀ x : Qubits ambient, P.syndromeBasisReport node member x = syndromeRaw →
      (∀ g, P.decoderBasisBellReport node member g x = decoderRaw g) →
      let kept := fun j : Fin 3 => P.decoderPacketReport x (node.retainedPacket member j)
      let rest := (selectedRegister firstCandidateAddress (Report v) (P.decoderWorkingReport node member 11 x)).2
      state x = c * ((authenticatedMagicColumn π (final ∘ firstCandidateAddress) kept *
        (discarded (P.nodeMemoryWord node member x) * coeff)) * restAmp rest)

/-- A physically independent complement supplies the complete strict
154-command branch, with no extra amplitude-preservation premises. -/
theorem projectPlacedNode_honestSpectator (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (initialKeys : RegisterKeys v 42) (syndromeKeys : RegisterKeys v 78)
    (decoderKeys : DecoderPairKeys v) (pads : Fin 14 → OriginalUsePads v) (b : Fin 14 → UseDecodedRecord)
    (useRaw : Fin 14 → UseBankReports v) (syndromeRaw : SyndromeRegisters (Report v)) (decoderRaw : Fin 11 → BellRecord v)
    (order : Fin 14 → Fin 3 → Bool) (extra : Fin 14 → (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ)
    (η : P.NativeNodeSpectator node member → ℂ)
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
    let outside := η ∘ P.nodeMemorySpectators node member
    let resources := P.honestOrderedNodeResources node member split tr π syndromeKeys decoderKeys pads b order extra outside
    let initial : QState ambient := fun x => encodeRegister v 42 π initialKeys
      (fun a (_ : Unit) => initializeThreeOuterBlocks (fun _ : Unit => 1) (transversalBasis a) ())
      (ambientPacketBasis q x).1 () * resources x
    let discarded := P.orderedNodeDiscardedAmplitude node member split tr π pads b useRaw order extra outside
    P.PlacedNodeRetainedOutput node member π syndromeKeys syndromeRaw decoderRaw final c discarded
      (P.projectPlacedNode node member split tr useRaw syndromeRaw decoderRaw initial) := by
  intro q outside resources initial discarded
  have hOuter (x : Qubits ambient) : resources (P.outerEncoderReferenceWord node x) = resources x :=
    P.honestOrderedNodeResources_outerReference node member split tr π syndromeKeys decoderKeys pads b order extra outside x
      (congrArg η (P.nodeMemorySpectators_outer node member x))
  have hOutside (j : Fin 14) (x : Qubits ambient) (a : RegisterBasis v (Fintype.card UseBankPacket)) :
      outside (P.nodeMemoryWord node member (P.replaceUseBank node member j x a)) = outside (P.nodeMemoryWord node member x) :=
    congrArg η (P.nodeMemorySpectators_replace node member j x a)
  exact P.projectPlacedNode_honestOrdered node member split tr π initialKeys syndromeKeys decoderKeys pads b useRaw syndromeRaw
    decoderRaw order extra outside hOuter hOutside hDecode hMember hInput hOutput final c hAccepted

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
