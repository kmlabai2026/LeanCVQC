import Theorems.Lem_QSampVerif_CCZNativeOriginalPreparedMass

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3200000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- A strict physical node branch outputs the authenticated retained packets
and a residue on the retired wires. The outside amplitude is the original
one, even when the live input predates the current node's member choice. -/
theorem originalPreparedNode_factor (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (node : CCZTreeNode depth) (members fixed : CCZPublicMembers depth)
    (hEarlier : ∀ u : CCZTreeNode depth,
      (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal node).val → members u = fixed u)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (child : Fin 14 → RegisterKeys v 3) (decoded : Fin 14 → UseDecodedRecord)
    (raw : OriginalNodeRecords v) (final : RegisterKeys v 42) (c : ℂ)
    (outside : QState ambient) (hOutside : SupportedAwayFrom (Set.range (P.fullBankPlace node fixed)) outside) :
    let π := PreparationTreeKind.reportPerm v P.π
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) hDigits
    let order (i : Fin 14) (g : Fin 3) :=
      P.auxOriginalOrder gates reports hDigits hSlots node (.inr (.inr (.inr (finProdFinEquiv (i,g)))))
    ∀ (hUse : ∀ i, OriginalUseDecoded split tracks π i (order i) K (originalNodeUseInput K child i) (raw.1 i) (decoded i))
      (hMember : ∀ i, members node i = orderedNativeUseMembers (useDecodedBit (decoded i).2.2) (order i))
      (hDecoder : decoderFramePrefix π (originalNodeDecoderKeys K) raw.2.2
        (runThreeBlockCnotKeys outerDecoderGates
          (syndromeDataKeys (runSyndromeKeys (originalNodeSyndromeKeys node members split tracks π K child decoded)))) 11 =
            some (final,c)),
    let R := originalNodeReplay node members split tracks π K child decoded order raw.1 raw.2.1 raw.2.2 final c
      (fun i => by rw [originalNodeUsePads,hMember]; exact hUse i) hMember hDecoder
    let input := P.originalPreparedNodeInput gates reports hDigits hSlots node fixed child outside
    ∃ retired : QState ambient,
      (∀ x y, P.RetiredAgree node members x y → retired x = retired y) ∧
      P.projectPlacedNode node members split tracks raw.1 raw.2.1 raw.2.2 input =
        fun x => P.honestNodeKeptColumn node members split tracks π R x * (retired x * outside x) := by
  intro π K order hUse hMember hDecoder R input
  have hSupport : SupportedAwayFrom (Set.range (P.fullBankPlace node members)) outside := by
    rw [P.fullBankPlace_agrees node members fixed hEarlier]
    exact hOutside
  let η := P.literalNodeOutsideAmplitude node members outside
  let analytic := P.honestPlacedNodeInput node members split tracks π R η
  have hInput : analytic = input := by
    have he := P.originalNodeReplayInput_eq gates reports hDigits hSlots node members split tracks child decoded
      raw final c η hUse hMember hDecoder
    change analytic = _ at he
    calc
      analytic = _ := he
      _ = P.originalPreparedNodeInput gates reports hDigits hSlots node members child outside := by
        funext x
        dsimp only [originalPreparedNodeInput, η]
        rw [P.literalNodeOutsideAmplitude_word node members outside hSupport]
      _ = input := P.originalPreparedNodeInput_agrees gates reports hDigits hSlots node members fixed hEarlier child outside
  obtain ⟨retired,hRetired,hOut⟩ := P.honestPlacedNode_factor node members split tracks π R η
  refine ⟨retired,hRetired,?_⟩
  change P.projectPlacedNode node members split tracks raw.1 raw.2.1 raw.2.2 analytic = _ at hOut
  rw [hInput] at hOut
  refine hOut.trans ?_
  funext x
  exact congrArg (fun z => P.honestNodeKeptColumn node members split tracks π R x * (retired x * z))
    (P.literalNodeOutsideAmplitude_word node members outside hSupport x)

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
