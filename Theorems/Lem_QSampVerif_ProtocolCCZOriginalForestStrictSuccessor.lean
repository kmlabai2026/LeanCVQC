import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPadFibre

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical

attribute [local irreducible] originalNodeRetainedTapeEquiv

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10)

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {P : Prover} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : Roots R → CCZPublicMembers depth) (j : Roots R) (node : CCZTreeNode depth)

/-- A strict original use, syndrome, and Bell refinement supplies the
genuine next whole-forest family for every independent surviving key. -/
theorem next_of_clearRefinement
    (L : OriginalCCZPhysicalBoundaryFamily R member (R.literalForestNodeEquiv (j,node)).val V x start gates reports split tracks lam C)
    (raw : Path P (start+(R.literalForestNodeEquiv (j,node)).val*Rounds) Rounds)
    (π : Equiv.Perm (Positions v)) (F : NativePacketPathFields P.n)
    (b : Fin 14 → UseDecodedRecord) (bell : Fin 11 → BellLabel)
    (hUseWidths : ∀ k : Fin (14*10), nativeUseLayerGroupWidth v k ≤
      ((List.ofFn ((originalNodeFieldSuffix F 1).raw k)).take (V.msgBound x)).length)
    (hSynWidth : 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take (V.msgBound x)).length)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (hCode : ∀ p, (onNode R member j node L p raw).run.π = π)
    (hFields : ∀ p, (onNode R member j node L p raw).publicFields = F)
    (hPick : ∀ p, (onNode R member j node L p raw).selected (b,bell))
    (y : Outcomes v split tracks π (nativeCCZOriginalLayerRaw v (V.msgBound x) (originalNodeFieldSuffix F 1)) b)
    (w : Syn v) (hw : w ∈ nativeOriginalSyndromeAccept v π)
    (z : OriginalDecoderLabelOutcomes π (V.msgBound x) (originalNodeFieldSuffix F 143) bell) :
    ∃ after : OriginalCCZPhysicalBoundaryFamily R member ((R.literalForestNodeEquiv (j,node)).val+1)
        V x start gates reports split tracks lam C,
      ReplaysNode R member j node L after raw := by
  obtain ⟨q,s,d,h⟩ := originalNodeTapeGuards_of_clearRefinement split tracks π (V.msgBound x) F b bell
    hUseWidths hSynWidth y w hw z
  let r : Fin 14 → UseDiscardedPads (Report v × Report v) := Classical.choice inferInstance
  let i : OriginalDecoderInactiveSlot → Pad (Positions v) := fun _ => ⟨0,0⟩
  let u : OriginalNodeUnopenedKeys v := fun _ _ _ => ⟨0,0⟩
  apply next R member j node L raw π F (b,bell) q s d r i u hUse hSyn hBell hCode hFields hPick
  intro l
  exact h r i l

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
