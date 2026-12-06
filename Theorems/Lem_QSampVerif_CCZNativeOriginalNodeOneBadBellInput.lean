import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeOneBadClearData
import Theorems.Lem_QSampVerif_CCZNativeOriginalOneBadDecoderRows

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev Count := 14*10
private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 Count
private abbrev SynMask (v : ℕ) := SyndromeRegisters (Pad (Positions v))
private abbrev SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 Count

/-- The actual original 140-use refinement and accepted syndrome row
give the reconstructed eleven Bell inputs on the original decoder
chart. Their scalar includes the flagged child operation and the
distinct original lower and syndrome reports. -/
theorem originalNodeOneBadBellInput_rows
    [Fintype (P.Passive node member)] [DecidableEq (P.Passive node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (bad : Fin 14) (q : Mask v) (y : Outcomes v split tr π raw b)
    (hLow : ∀ i : NativeUseOtherInvocations bad, nativeUseLayerLocallyLow v i 0 Count q)
    (aux : UseAuxiliaryPads (Pad (Positions v))) (magic : CoordinateTriple v → ℂ) (η : P.Passive node member → ℂ)
    (s : SynWord v) (d : SynMask v) (hs : s ∈ nativeOriginalSyndromeAccept v π) :
    let T := nativeUseLayerTerminalEquiv v split tr (P.Passive node member)
    let ξ := P.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad magic η)
    let lower := P.originalUseDecoderLowerBank node member
    let ref := P.originalNodeDecoderPassiveSpectators node member split tr
    let f (r : P.Ext node member) :=
      nativeUseOtherBranchGain v split tr π raw b bad q y * oneBadGoodLower v tr bad (lower r)
    let K (r : P.Ext node member) := nativeUseBadWorkingKraus v split tr π magic
      (nativeUseOneBadLocalMask v bad q) (b bad) (nativeUseOneBadLocalWords v split tr π raw b bad y)
      (lower r bad) * nativeUseBadIdealCCZ v
    let D := P.originalNodeArbitraryDecoderData node member split tr
      (fun w r => nativeUseLayerPhysicalClearRead v split tr π raw b q y ξ (T.symm (w,r)))
    let c (r : P.Ext node member) := originalClearSyndromePauliScalar π s d *
      oneBadCoefficient v bad (K r) (unpermuteSyndromeFlips π d)
    P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π
      (s+(nativeOriginalSyndromeMaskEquiv v d).1) D) =
      originalDecoderReconstructedRows π bad d (fun r => c r * (f r * η (ref r))) := by
  intro T ξ lower ref f K D c
  let η' (r : P.Ext node member) := f r * η (ref r)
  let a (u : RegisterBasis v 42) (r : P.Ext node member) :=
    syndromeLiveOperator bad (K r) (sourceClearSyndromeData v (originalDecoderSyndromeLogicalPhase η')) u r
  have hD : D = a := P.originalNodeArbitraryDecoderData_oneBad node member split tr π raw b bad q y hLow aux magic η
  let rows (F : RegisterBasis v 42 → P.Ext node member → ℂ) :=
    P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π
      (s+(nativeOriginalSyndromeMaskEquiv v d).1) F)
  have hRows := P.originalDecoderClearRows_oneBad node member π bad s d hs K η'
  dsimp only at hRows
  exact (congrArg rows hD).trans hRows

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
