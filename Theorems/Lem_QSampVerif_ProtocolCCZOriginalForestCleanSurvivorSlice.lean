import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestSurvivorSlice
import Theorems.Lem_QSampVerif_CCZNativeOriginalGuardedParentSlice
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalArbitraryCCZRoot

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 10900
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Clear (v depth : ℕ) := MagicSource depth → RegisterBasis v 3 → ℂ
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Fresh (v lam ambient : ℕ) (C : TargetCircuit) :=
  TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10)

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
variable (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
variable (hJobs : R.jobs = protocolPreparationJobs lam C)

/-- On a below-threshold one-bad-child node, each admitted clear
refinement produces the ideal next pure forest. Its multiplier is
the exact original low-node coefficient. -/
theorem originalCCZForestCleanSurvivorSlice {n : ℕ}
    (member : Roots R → CCZPublicMembers depth) (j : Roots R) (node : CCZTreeNode depth)
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (clear : Roots R → Clear v depth) (old new : R.OriginalCCZForestSlot lam C → Pad (Positions v))
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : Fresh v lam ambient C)
    (retired : Roots R → QState ambient) (blank : QState ambient) (live : RegisterKeys v 3)
    (hPad : ∀ p ∈ R.OriginalCCZForestOutside (lam := lam) (C := C) member j node, new p = old p)
    (hLive : ∀ r, new (.inl (j,node.retainedPacket (member j) r)) = live r)
    (cap : ℕ) (F : NativePacketPathFields n) (b : Fin 14 → UseDecodedRecord) (decoded : Fin 11 → BellLabel)
    (bad : Fin 14) (q : Mask v)
    (y : Outcomes v split tr R.π (nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)) b)
    (aux : UseAuxiliaryPads (Pad (Positions v))) (magic : CoordinateTriple v → ℂ)
    (s : Syn v × Syn v) (w : Syn v) (hw : w ∈ nativeOriginalSyndromeAccept v R.π)
    (d : OriginalDecoderPauliTape v) (opened : OriginalNodeOpenedKeys v) (localOrder : Fin 14 → Fin 3 → Bool)
    (hLow : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) ((nativeOriginalSyndromeMaskEquiv v).symm s)
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = none) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let P := R.originalCCZReplayBlock B hJobs j
    let column := R.originalCCZForestPaddedColumns member clear old j
    let done := R.originalCCZTreePrefix k j
    let tail := (cczTreeNodeOrder depth).drop ((cczTreeNodeOrdinal node).val+1)
    let ext := R.originalCCZForestTreeExternalKet B hJobs k member gates reports hSlots clear old order fresh retired blank j
    let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let BF := originalNodeFieldSuffix F 143
    let syn := (nativeOriginalSyndromeMaskEquiv v).symm s
    let ψ (a : Fin 14 → RegisterBasis v 3) := originalNodeOneBadChildColumn v bad magic (fun _ : Unit => 1) a ()
    ∀ [Fintype (P.OriginalNodeLoadedReference node (member j))]
      [DecidableEq (P.OriginalNodeLoadedReference node (member j))],
    P.TreeResidueSupported (member j) done (retired j) →
    P.TreeExternal (member j) ext →
    ∀ (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr 0 (P.OriginalNodeLoadedReference node (member j))) ℂ),
    let Q := P.originalNodeCompressedCiphertextOperator node (member j) split tr cap F q s d G
    let Re := originalDecoderRetainedPauli (Ref := P.OriginalDecoderExternalReference node (member j))
      (originalDecoderReconstructedOutsidePauli bad syn)
    P.originalNodeFrontierBellSlice node (member j) gates reports B.keyDigits hSlots split tr R.π cap BF raw b q y (w+s.1)
      decoded d records (originalPlacedTailReports v cap F) Q live ψ column done tail (retired j) ext =
      if Nonempty (OriginalDecoderLabelOutcomes R.π cap BF decoded) then
      ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, ∑ t : SyndromeRetiredBank v,
        (↑(originalNodeOneBadFrontierWeight split tr R.π cap F raw bad q syn d magic w b y t decoded) : ℂ) •
          ∑ a : Alt v, amplitudeDensity
            (P.originalNodeFrontierAmbientOperator node (member j) split tr records (originalPlacedTailReports v cap F)
              (Q*Re) i l a *ᵥ R.originalCCZForestSurvivorKet B hJobs member j node gates reports hSlots split tr clear new
                order fresh retired blank (authenticatedMagicColumn (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩))
                records (originalPlacedTailReports v cap F) i l)
      else 0 := by
  intro k P column done tail ext raw records BF syn ψ _ _ hRet hExt G Q Re
  have hOrder := (R.originalCCZTreePrefix_next node (j := j)).1
  have hs := P.originalNodePhysicalBellSlice_cleanGuarded node (member j) gates reports B.keyDigits hSlots split tr R.π
    cap F decoded b bad q y aux magic s w hw d live G hLow opened localOrder column hOrder (retired j) ext hRet hExt
  rw [hs]
  split
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun t _ => ?_
    apply congrArg ((_ : ℂ) • ·)
    have he := R.originalCCZForestPureKet_survivor B hJobs member j node gates reports hSlots split tr clear old new order fresh
      retired blank (authenticatedMagicColumn (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩))
      live hPad hLive records (originalPlacedTailReports v cap F) i l (Q*Re)
    have hEnc : originalPaddedChildColumn R.π live (authenticatedMagicColumn (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩)) =
        authenticatedMagicColumn R.π live := by
      funext a
      exact originalPaddedChildColumn_magic R.π live a
    rw [hEnc] at he
    exact he
  · rfl

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
