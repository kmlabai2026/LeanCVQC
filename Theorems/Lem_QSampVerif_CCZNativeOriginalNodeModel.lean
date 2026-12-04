import Theorems.Lem_QSampVerif_CCZNativeOriginalStrictReplay
import Theorems.Lem_QSampVerif_CCZNativeTreeRosterReplay

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 1800

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation

noncomputable section

variable {v depth : ℕ}
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))

/-- The strict local inputs and decoder result determining one original
analytic node. -/
structure OriginalNodeReplayData (n : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (aux : CCZNodeAuxPacket → Pad (Positions v)) (keys : Fin 14 → RegisterKeys v 3)
    (secret : Fin 14 → Fin 3 → Bool) (raw : OriginalNodeRecords v) (decoded : Fin 14 → UseDecodedRecord) where
  final : RegisterKeys v 42
  scalar : ℂ
  use_eq : ∀ i, let pads := originalNodeUsePads n member tracks aux keys i
    decodeNativeUse split tracks π (originalNativeUseAux pads) (originalNativeUseKeys pads) (useBankRawRecord (raw.1 i)) = some (decoded i)
  member_eq : ∀ i, member n i = orderedNativeUseMembers (useDecodedBit (decoded i).2.2) (secret i)
  decoder_eq : decoderFramePrefix π (originalNodeDecoderKeys aux) raw.2.2
    (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys
      (originalNodeSyndromeKeys n member split tracks π aux keys decoded)))) 11 = some (final,scalar)

variable {split tracks π}
variable {node : CCZTreeNode depth} {member : CCZPublicMembers depth}
variable {aux : CCZNodeAuxPacket → Pad (Positions v)} {keys : Fin 14 → RegisterKeys v 3}
variable {secret : Fin 14 → Fin 3 → Bool} {raw : OriginalNodeRecords v} {decoded : Fin 14 → UseDecodedRecord}

namespace OriginalNodeReplayData

variable (data : OriginalNodeReplayData split tracks π node member aux keys secret raw decoded)

/-- The analytic replay of this exact original node. -/
def replay : HonestPlacedNodeReplay (v := v) node member split tracks π :=
  originalNodeReplay node member split tracks π aux keys decoded secret raw.1 raw.2.1 raw.2.2 data.final data.scalar
    data.use_eq data.member_eq data.decoder_eq

private theorem prepared :
    PostFourBasicPads node member split tracks π data.replay aux ∧
      nativeControlledRootPadChart node member split tracks π data.replay aux ∧
      data.replay.inactive = originalNodeInactive node member π aux secret := by
  unfold replay
  exact ⟨originalNodeReplay_postFourBasic node member split tracks π aux keys decoded secret raw.1 raw.2.1 raw.2.2
    data.final data.scalar data.use_eq data.member_eq data.decoder_eq,
    originalNodeReplay_controlled node member split tracks π aux keys decoded secret raw.1 raw.2.1 raw.2.2
      data.final data.scalar data.use_eq data.member_eq data.decoder_eq,rfl⟩

theorem raw_fields : data.replay.useRaw = raw.1 ∧ data.replay.syndromeRaw = raw.2.1 ∧
    data.replay.decoderRaw = raw.2.2 ∧ data.replay.order = secret := ⟨rfl,rfl,rfl,rfl⟩

theorem final_fields : (data.replay.final,data.replay.decoderScalar) = (data.final,data.scalar) := rfl

theorem child (i : Fin 14) : childInitialKeys node member split tracks π data.replay i = keys i :=
  originalNodeReplay_child node member split tracks π aux keys decoded secret raw.1 raw.2.1 raw.2.2
    data.final data.scalar data.use_eq data.member_eq data.decoder_eq i

end OriginalNodeReplayData

/-- A tree replay uses the canonical original inputs and the decoded
controls of the same raw node record. -/
def OriginalNodeReplayMatches (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (n : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (aux : CCZNodeAuxPacket → Pad (Positions v)) (keys : Fin 14 → RegisterKeys v 3)
    (secret : Fin 14 → Fin 3 → Bool) (raw : OriginalNodeRecords v)
    (model : HonestPlacedNodeReplay (v := v) n member split tracks π) : Prop :=
  ∃ data : OriginalNodeReplayData split tracks π n member aux keys secret raw
    (originalNodeDecodedCandidates split tracks π secret aux keys raw.1), model = data.replay

theorem OriginalNodeReplayMatches.prepared {model : HonestPlacedNodeReplay (v := v) node member split tracks π}
    (h : OriginalNodeReplayMatches split tracks π node member aux keys secret raw model) :
    PostFourBasicPads node member split tracks π model aux ∧ nativeControlledRootPadChart node member split tracks π model aux ∧
      model.inactive = originalNodeInactive node member π aux secret := by
  obtain ⟨data,rfl⟩ := h
  exact data.prepared

theorem OriginalNodeReplayMatches.members {model : HonestPlacedNodeReplay (v := v) node member split tracks π}
    (h : OriginalNodeReplayMatches split tracks π node member aux keys secret raw model) :
    member node = originalNodeDerivedMembers split tracks π secret aux keys raw.1 := by
  obtain ⟨data,_⟩ := h
  funext i
  exact (data.member_eq i).trans (originalNodeDerivedMembers_at split tracks π secret aux keys raw.1 i).symm

theorem OriginalNodeReplayMatches.child {model : HonestPlacedNodeReplay (v := v) node member split tracks π}
    (h : OriginalNodeReplayMatches split tracks π node member aux keys secret raw model) (i : Fin 14) :
    childInitialKeys node member split tracks π model i = keys i := by
  obtain ⟨data,rfl⟩ := h
  exact data.child i

/-- Reuse a node's raw certificate under the identical child-key table
at a physical frontier. -/
theorem OriginalNodeReplayMatches.transport_child {model : HonestPlacedNodeReplay (v := v) node member split tracks π}
    (h : OriginalNodeReplayMatches split tracks π node member aux keys secret raw model)
    (children : Fin 14 → RegisterKeys v 3) (hChildren : ∀ i, childInitialKeys node member split tracks π model i = children i) :
    OriginalNodeReplayMatches split tracks π node member aux children secret raw model := by
  have he : keys = children := funext fun i => (h.child i).symm.trans (hChildren i)
  exact Eq.mp (congrArg (fun inputs => OriginalNodeReplayMatches split tracks π node member aux inputs secret raw model) he) h

/-- The strict raw decoder produces the retained pads and scalar of
the certified original model. -/
theorem OriginalNodeReplayMatches.decode_eq {model : HonestPlacedNodeReplay (v := v) node member split tracks π}
    (h : OriginalNodeReplayMatches split tracks π node member aux keys secret raw model) :
    let decoded := originalNodeDecodedCandidates split tracks π secret aux keys raw.1
    decoderFramePrefix π (originalNodeDecoderKeys aux) raw.2.2
      (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys
        (originalNodeSyndromeKeys node member split tracks π aux keys decoded)))) 11 =
      some (model.final,model.decoderScalar) := by
  intro decoded
  obtain ⟨data,hModel⟩ := h
  have hFinal := (congrArg (fun (m : HonestPlacedNodeReplay (v := v) node member split tracks π) => (m.final,m.decoderScalar)) hModel).trans data.final_fields
  exact data.decoder_eq.trans (congrArg some hFinal.symm)

/-- The inactive member of an original replay is the physical column
of the untouched prepared member at each original gadget address. -/
theorem OriginalNodeReplayMatches.placedInactive {ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    {model : HonestPlacedNodeReplay (v := v) node member split tracks π}
    (h : OriginalNodeReplayMatches split tracks π node member aux keys secret raw model) (i : Fin 14) (x : QAlgorithms.Qubits ambient) :
    model.inactive i (P.placedInactiveAux node member i x) =
      ∏ g : Fin 3, P.placedDecoratedMember node π aux i g (!(member node i g)) (model.order i g) x := by
  obtain ⟨data,rfl⟩ := h
  rfl

private theorem originalNode_use_eq
    (hUse : ∀ i, OriginalUseDecoded split tracks π i (secret i) aux (originalNodeUseInput aux keys i) (raw.1 i) (decoded i))
    (hMember : ∀ i, member node i = orderedNativeUseMembers (useDecodedBit (decoded i).2.2) (secret i)) :
    ∀ i, let pads := originalNodeUsePads node member tracks aux keys i
      decodeNativeUse split tracks π (originalNativeUseAux pads) (originalNativeUseKeys pads) (useBankRawRecord (raw.1 i)) = some (decoded i) := by
  intro i
  dsimp only
  rw [originalNodeUsePads,hMember i]
  exact hUse i

private theorem OriginalNodeReplayData.model_exists
    (data : OriginalNodeReplayData split tracks π node member aux keys secret raw
      (originalNodeDecodedCandidates split tracks π secret aux keys raw.1))
    (hResult : originalNodeStrictResult split tracks π secret aux keys node raw = some (member node,data.final,data.scalar)) :
    ∃ model : HonestPlacedNodeReplay (v := v) node member split tracks π,
      originalNodeStrictResult split tracks π secret aux keys node raw = some (member node,model.final,model.decoderScalar) ∧
      model.useRaw = raw.1 ∧ model.syndromeRaw = raw.2.1 ∧ model.decoderRaw = raw.2.2 ∧ model.order = secret ∧
      (∀ i, childInitialKeys node member split tracks π model i = keys i) ∧
      OriginalNodeReplayMatches split tracks π node member aux keys secret raw model := by
  have hFields := data.raw_fields
  have he := congrArg (fun out : RegisterKeys v 42 × ℂ => some (member node,out)) data.final_fields.symm
  exact ⟨data.replay,hResult.trans he,hFields.1,hFields.2.1,hFields.2.2.1,hFields.2.2.2,data.child,⟨data,rfl⟩⟩

attribute [local irreducible] originalUseDecodedCandidate

theorem originalNodeStrict_use {n : CCZTreeNode depth}
    (hStrict : OriginalNodeStrictReplayAt split tracks π secret aux keys n raw) (i : Fin 14) :
    OriginalUseDecoded split tracks π i (secret i) aux (originalNodeUseInput aux keys i) (raw.1 i)
      (originalNodeDecodedCandidates split tracks π secret aux keys raw.1 i) := by
  unfold originalNodeDecodedCandidates
  exact originalUseDecodedCandidate_strict split tracks π i (secret i) aux (originalNodeUseInput aux keys i) (raw.1 i) (hStrict.1 i)

private theorem originalNodeStrict_decoderSome
    (hStrict : OriginalNodeStrictReplayAt split tracks π secret aux keys node raw)
    (hMember : member node = originalNodeDerivedMembers split tracks π secret aux keys raw.1) :
    let decoded := originalNodeDecodedCandidates split tracks π secret aux keys raw.1
    (decoderFramePrefix π (originalNodeDecoderKeys aux) raw.2.2
      (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys
        (originalNodeSyndromeKeys node member split tracks π aux keys decoded)))) 11).isSome = true := by
  intro decoded
  let run (syndrome : RegisterKeys v 78) := decoderFramePrefix π (originalNodeDecoderKeys aux) raw.2.2
    (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys syndrome))) 11
  have hSyndrome := originalNodeSyndromeKeys_eq_derived split tracks π secret aux keys node raw.1 member hMember
  exact (congrArg (fun syndrome => (run syndrome).isSome) hSyndrome).trans hStrict.2.2

private theorem originalNodeStrict_passedDecoder (out : Option (RegisterKeys v 42 × ℂ)) (h : out.isSome = true) :
    ∃ (final : RegisterKeys v 42) (scalar : ℂ), out = some (final,scalar) := by
  obtain ⟨⟨final,scalar⟩,hOut⟩ := Option.isSome_iff_exists.mp h
  exact ⟨final,scalar,hOut⟩

private theorem originalNodeStrict_members
    (hMember : member node = originalNodeDerivedMembers split tracks π secret aux keys raw.1) (i : Fin 14) :
    member node i = orderedNativeUseMembers
      (useDecodedBit (originalNodeDecodedCandidates split tracks π secret aux keys raw.1 i).2.2) (secret i) :=
  (congrFun hMember i).trans (originalNodeDerivedMembers_at split tracks π secret aux keys raw.1 i)

private theorem originalNodeReplayData_of_inputs
    (hUse : ∀ i, OriginalUseDecoded split tracks π i (secret i) aux (originalNodeUseInput aux keys i) (raw.1 i) (decoded i))
    (hMember : ∀ i, member node i = orderedNativeUseMembers (useDecodedBit (decoded i).2.2) (secret i))
    (final : RegisterKeys v 42) (scalar : ℂ)
    (hDecoder : decoderFramePrefix π (originalNodeDecoderKeys aux) raw.2.2
      (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys
        (originalNodeSyndromeKeys node member split tracks π aux keys decoded)))) 11 = some (final,scalar)) :
    Nonempty (OriginalNodeReplayData split tracks π node member aux keys secret raw decoded) :=
  ⟨⟨final,scalar,originalNode_use_eq hUse hMember,hMember,hDecoder⟩⟩

/-- Construct one analytic node from its accepted raw word. This keeps
its actual decoder result and the child-key inputs available to the
physical frontier proof. -/
theorem originalNodeModel_fromStrict (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (n : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (aux : CCZNodeAuxPacket → Pad (Positions v)) (keys : Fin 14 → RegisterKeys v 3)
    (secret : Fin 14 → Fin 3 → Bool) (r : OriginalNodeRecords v)
    (hStrict : OriginalNodeStrictReplayAt split tracks π secret aux keys n r)
    (hMember : member n = originalNodeDerivedMembers split tracks π secret aux keys r.1) :
    ∃ model : HonestPlacedNodeReplay (v := v) n member split tracks π,
      originalNodeStrictResult split tracks π secret aux keys n r = some (member n,model.final,model.decoderScalar) ∧
      model.useRaw = r.1 ∧ model.syndromeRaw = r.2.1 ∧ model.decoderRaw = r.2.2 ∧ model.order = secret ∧
      (∀ i, childInitialKeys n member split tracks π model i = keys i) ∧
      OriginalNodeReplayMatches split tracks π n member aux keys secret r model := by
  have hOutput := originalNodeStrict_decoderSome hStrict hMember
  obtain ⟨final,scalar,hDecoder⟩ := originalNodeStrict_passedDecoder _ hOutput
  have hExists := originalNodeReplayData_of_inputs (originalNodeStrict_use hStrict) (originalNodeStrict_members hMember)
    final scalar hDecoder
  let data := Classical.choice hExists
  have hResult := originalNodeStrictResult_resolved split tracks π secret aux keys n r hStrict member hMember
    data.final data.scalar data.decoder_eq
  exact data.model_exists hResult

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
