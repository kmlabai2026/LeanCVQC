import Theorems.Lem_QSampVerif_CCZNativeTreeRetired

set_option autoImplicit false
set_option maxRecDepth 5700
set_option maxHeartbeats 2600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
variable (π : Equiv.Perm (Positions v))

/-- The preparer's and previous child nodes' complete accepted keys, using
the actual raw reports and public member choices of this node. -/
structure HonestPlacedNodeReplay where
  initialKeys : RegisterKeys v 42
  syndromeKeys : RegisterKeys v 78
  decoderKeys : DecoderPairKeys v
  pads : Fin 14 → OriginalUsePads v
  decoded : Fin 14 → UseDecodedRecord
  useRaw : Fin 14 → UseBankReports v
  syndromeRaw : SyndromeRegisters (Report v)
  decoderRaw : Fin 11 → BellRecord v
  order : Fin 14 → Fin 3 → Bool
  inactive : Fin 14 → (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ
  final : RegisterKeys v 42
  decoderScalar : ℂ
  decode_eq : ∀ j, decodeNativeUse split tr π (originalNativeUseAux (pads j)) (originalNativeUseKeys (pads j))
    (useBankRawRecord (useRaw j)) = some (decoded j)
  member_eq : ∀ j, member node j = orderedNativeUseMembers (useDecodedBit (decoded j).2.2) (order j)
  input_eq : ∀ j (r : Fin 3), nativeUseBoundaryWorkingKeys split tr π (pads j) (decoded j) 0 (r.natAdd 3) =
    runThreeBlockCnotKeys outerEncoderGates initialKeys (transversalAddress j r)
  output_eq : ∀ j (r : Fin 3), nativeUseBoundaryWorkingKeys split tr π (pads j) (decoded j) 10 r =
    syndromeDataKeys syndromeKeys (transversalAddress j r)
  accepted_eq : decoderFramePrefix π decoderKeys decoderRaw
    (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys syndromeKeys))) 11 =
      some (final,decoderScalar)

variable (R : HonestPlacedNodeReplay (v:=v) node member split tr π)

/-- The three original authenticated candidate packets of the completed
node, at the physical addresses used by the parent. -/
noncomputable def honestNodeKeptColumn : QState ambient := fun x =>
  authenticatedMagicColumn π (R.final ∘ firstCandidateAddress)
    (fun j => P.decoderPacketReport x (node.retainedPacket member j))

/-- The basis tensor of the previously prepared node resources and an
arbitrary independent amplitude on the actual unused roster positions. -/
noncomputable def honestPlacedNodeInput (η : P.HonestOutsideNode node member → ℂ) : QState ambient :=
  let q := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
  let outside := η ∘ P.nodeSpectatorOutside node member ∘ P.nodeMemorySpectators node member
  let resources := P.honestOrderedNodeResources node member split tr π R.syndromeKeys R.decoderKeys
    R.pads R.decoded R.order R.inactive outside
  fun x => encodeRegister v 42 π R.initialKeys
    (fun a (_ : Unit) => initializeThreeOuterBlocks (fun _ : Unit => 1) (transversalBasis a) ())
    (ambientPacketBasis q x).1 () * resources x

/-- Exact factorization for the complete physical 154-command branch.
All accepted residue, including both kinds of strict report guards, reads
only addresses retired by the node. Its retained magic and independent
outside factors have exactly the original address maps. -/
theorem honestPlacedNode_factor (η : P.HonestOutsideNode node member → ℂ) :
    ∃ retired : QState ambient,
      (∀ x y, P.RetiredAgree node member x y → retired x = retired y) ∧
      P.projectPlacedNode node member split tr R.useRaw R.syndromeRaw R.decoderRaw
        (P.honestPlacedNodeInput node member split tr π R η) =
        fun x => P.honestNodeKeptColumn node member split tr π R x *
          (retired x * η (P.outsideNodeWord node member x)) := by
  classical
  let outside := η ∘ P.nodeSpectatorOutside node member ∘ P.nodeMemorySpectators node member
  let state := P.projectPlacedNode node member split tr R.useRaw R.syndromeRaw R.decoderRaw
    (P.honestPlacedNodeInput node member split tr π R η)
  have hRetained := P.projectPlacedNode_honestSpectator node member split tr π R.initialKeys
    R.syndromeKeys R.decoderKeys R.pads R.decoded R.useRaw R.syndromeRaw R.decoderRaw R.order R.inactive
      (η ∘ P.nodeSpectatorOutside node member) R.decode_eq R.member_eq R.input_eq R.output_eq
      R.final R.decoderScalar R.accepted_eq
  let discarded := P.orderedNodeDiscardedAmplitude node member split tr π R.pads R.decoded R.useRaw
    R.order R.inactive outside
  change P.PlacedNodeRetainedOutput node member π R.syndromeKeys R.syndromeRaw R.decoderRaw
    R.final R.decoderScalar discarded state at hRetained
  rcases hRetained with ⟨rest,_,hState⟩
  let guard (x : Qubits ambient) := P.syndromeBasisReport node member x = R.syndromeRaw ∧
    ∀ g, P.decoderBasisBellReport node member g x = R.decoderRaw g
  let coeff := referenceSyndromeAmplitude v π (syndromeReportKeys (runSyndromeKeys R.syndromeKeys))
    (zeroSyndromePads v) R.syndromeRaw
  let gain (x : Qubits ambient) :=
    ∏ i, orderedCCZGainColumn split tr i π (R.pads i) (R.decoded i) (R.useRaw i) (R.order i) (R.inactive i)
      (P.nodeMemoryBankBasis node member i (P.nodeMemoryWord node member x))
  let tail (x : Qubits ambient) :=
    rest (selectedRegister firstCandidateAddress (Report v) (P.decoderWorkingReport node member 11 x)).2
  let retired (x : Qubits ambient) := if guard x then R.decoderScalar * coeff * gain x * tail x else 0
  refine ⟨retired,?_,?_⟩
  · intro x y h
    have hGuard : guard x ↔ guard y := by
      unfold guard
      rw [P.syndrome_retired_congr node member h]
      simp only [P.decoderBell_retired_congr node member h]
    have hGain : gain x = gain y := by
      unfold gain
      apply Finset.prod_congr rfl
      intro i _
      rw [P.memoryBankBasis_retired_congr node member h i]
    have hTail : tail x = tail y := congrArg rest (P.decoderTail_retired_congr node member h)
    by_cases hg : guard x
    · simp only [retired,if_pos hg,if_pos (hGuard.mp hg),hGain,hTail]
    · simp only [retired,if_neg hg,if_neg (fun h => hg (hGuard.mpr h))]
  · change state = _
    funext x
    by_cases hx : guard x
    · have h := hState x hx.1 hx.2
      change state x = R.decoderScalar * ((P.honestNodeKeptColumn node member split tr π R x *
        (discarded (P.nodeMemoryWord node member x) * coeff)) * tail x) at h
      have hDiscard : discarded (P.nodeMemoryWord node member x) =
          gain x * η (P.outsideNodeWord node member x) := rfl
      rw [h,hDiscard]
      simp only [retired,if_pos hx]
      ring
    · have h := P.projectPlacedNode_zero_unless_reports node member split tr R.useRaw R.syndromeRaw R.decoderRaw
        (P.honestPlacedNodeInput node member split tr π R η) x hx
      change state x = 0 at h
      simp only [h,retired,if_neg hx,zero_mul,mul_zero]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
