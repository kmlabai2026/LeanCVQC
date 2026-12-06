import Theorems.Lem_QSampVerif_CCZNativeOriginalParentReference
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeOneBadBellInput

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 4600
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
private abbrev Rest := P.OriginalDecoderNoLowerReference node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 Count
private abbrev SynMask (v : ℕ) := SyndromeRegisters (Pad (Positions v))
private abbrev SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 Count

/-- The original scalar after a one-bad use and accepted syndrome
refinement, indexed by the exact private lower reports. -/
noncomputable def originalNodeOneBadBellScalar
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (bad : Fin 14) (q : Mask v) (y : Outcomes v split tr π raw b)
    (magic : CoordinateTriple v → ℂ) (s : SynWord v) (d : SynMask v)
    (l : Fin 14 → RegisterBasis v 6) : ℂ :=
  let f := nativeUseOtherBranchGain v split tr π raw b bad q y * oneBadGoodLower v tr bad l
  let K := nativeUseBadWorkingKraus v split tr π magic
    (nativeUseOneBadLocalMask v bad q) (b bad) (nativeUseOneBadLocalWords v split tr π raw b bad y)
    (l bad) * nativeUseBadIdealCCZ v
  let c := originalClearSyndromePauliScalar π s d * oneBadCoefficient v bad K (unpermuteSyndromeFlips π d)
  c * f

/-- Tracing out the original lower words leaves the clear lower
coefficient on its exact passive reference. Apply this with the complete
coefficient `originalNodeOneBadBellScalar` of the accepted syndrome row. -/
theorem originalNodeLowerCoefficient_passive
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (c : (Fin 14 → RegisterBasis v 6) → ℂ) (η : P.Passive node member → ℂ)
    (l : SyndromeRetiredBank v) (r : P.Rest node member) :
    let K := P.originalDecoderLowerBasis node member
    let E := P.originalNodeParentReferenceEquiv node member split tr
    let x := K.symm (l,r)
    c (P.originalUseDecoderLowerBank node member x) *
      η (P.originalNodeDecoderPassiveSpectators node member split tr x) =
        c (fun i j => l (i,j)) * η (E r).2 := by
  dsimp only
  have hL : P.originalUseDecoderLowerBank node member
      ((P.originalDecoderLowerBasis node member).symm (l,r)) = fun i j => l (i,j) := by
    funext i j
    exact P.originalNodeParentReference_lower node member l r i j
  have hR := P.originalNodeParentReference_passive node member split tr l r
  dsimp only at hR
  exact congrArg₂ (fun a b => c a * η b) hL hR

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
