import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestStrictSuccessor
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeRefinementLaw

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 11400
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical

private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Rounds := cczDistillationNodeRounds
private abbrev Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {V : ClassicalVerifier} {x : Str} {P : Prover}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : Roots R → CCZPublicMembers depth)
variable (j : Roots R) (node : CCZTreeNode depth)

private noncomputable abbrev rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev Pads (lam : ℕ) (C : TargetCircuit) :=
  R.originalCCZForestSlots lam C (rank R j node) member → Pad (Positions v)

/-- Positive original low refinements imply that the literal controller
admits this very raw node and selected member. -/
theorem admitted_of_nodeRefinement
    (L : OriginalCCZPhysicalBoundaryFamily R member (rank R j node) V x start gates reports split tracks lam C)
    (raw : Path P (start+rank R j node*Rounds) Rounds)
    (π : Equiv.Perm (Positions v)) (F : NativePacketPathFields P.n)
    (hUseWidths : ∀ k : Fin (14*10), nativeUseLayerGroupWidth v k ≤
      ((List.ofFn ((originalNodeFieldSuffix F 1).raw k)).take (V.msgBound x)).length)
    (hSynWidth : 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take (V.msgBound x)).length)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (hCode : ∀ p, (onNode R member j node L p raw).run.π = π)
    (hFields : ∀ p, (onNode R member j node L p raw).publicFields = F)
    (keep : Labels → Prop) (hPick : ∀ p b, (onNode R member j node L p raw).selected b ↔ keep b)
    (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (clear : Fin 14 → RegisterBasis v 3 → ℂ) (bad : Option (Fin 14)) :
    let cap := V.msgBound x
    let rawUse := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
    (∃ z : OriginalCCZNodeRefinement split tracks π cap F rawUse bad,
      originalCCZNodeRefinementWeight split tracks π cap F rawUse q s d clear keep (bad := bad) z ≠ 0) →
    ∃ (p : Pads R member j node lam C) (s : NativeCCZKeyState v),
      let W := onNode R member j node L p raw
      W.run.stateAt split tracks start cap W.nextTranscript = some s ∧
        cczStateMembers (W.root.val*cczDistillationNodes depth) s.verifierState W.node = W.member W.root W.node := by
  intro cap rawUse hz
  obtain ⟨z,hz⟩ := hz
  let b := originalCCZNodeRefinementLabels (bad := bad) z
  obtain ⟨hb,⟨y⟩,⟨w,hw⟩,⟨r⟩⟩ := originalCCZNodeRefinement_of_nonzero split tracks π cap F rawUse q s d clear keep z hz
  exact admitted_of_clearRefinement R member j node L raw π F b.1 b.2 hUseWidths hSynWidth
    hUse hSyn hBell hCode hFields (fun p => (hPick p b).2 hb) y w hw r

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
