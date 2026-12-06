import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureSurvivor
import Theorems.Lem_QSampVerif_CCZNativeOriginalFrontierArbitrarySlice

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10900
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
variable (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
variable (hJobs : R.jobs = protocolPreparationJobs lam C)

private abbrev Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev Members := R.Roots → CCZPublicMembers depth
private abbrev Clear := R.Roots → MagicSource depth → RegisterBasis v 3 → ℂ
private abbrev Fresh (v lam ambient : ℕ) (C : TargetCircuit) :=
  TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient
private abbrev Use (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Tail (v : ℕ) :=
  ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) × (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10)

/-- The actual next global pure forest ket when this node emits one
specified clear parent and one physical retired report. -/
noncomputable def originalCCZForestSurvivorKet (member : R.Members) (j : R.Roots) (node : CCZTreeNode depth)
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (clear : R.Clear) (pad : R.OriginalCCZForestSlot lam C → Pad (Positions v))
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : Fresh v lam ambient C)
    (retired : R.Roots → QState ambient) (blank : QState ambient)
    (parent : RegisterBasis v 3 → ℂ) (records : Use v) (tail : Tail v) (i : Inactive v) (l : SyndromeRetiredBank v) :
    QState ambient :=
  let k := (R.literalForestNodeEquiv (j,node)).val
  let P := R.originalCCZReplayBlock B hJobs j
  let E := P.originalNodeRetiredParentPlacement node (member j) split tr
  let retired' := Function.update retired j (fun x => if (E x).2 = (records,tail,i,l) then retired j x else 0)
  let next := Function.update clear j (Function.update (clear j) (.inr node) parent)
  R.originalCCZForestPureKet B hJobs (k+1) member gates reports hSlots next pad order fresh retired' blank

/-- Every original arbitrary Bell refinement gives its exact nonnegative
weight and a normalized whole-forest survivor. The private clear
refinement changes only the one clear parent. -/
theorem originalCCZForestArbitrarySurvivorSlice {n : ℕ}
    (member : R.Members) (j : R.Roots) (node : CCZTreeNode depth)
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (clear : R.Clear) (old new : R.OriginalCCZForestSlot lam C → Pad (Positions v))
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : Fresh v lam ambient C)
    (retired : R.Roots → QState ambient) (blank : QState ambient) (live : RegisterKeys v 3)
    (hPad : ∀ p ∈ R.OriginalCCZForestOutside (lam := lam) (C := C) member j node, new p = old p)
    (hLive : ∀ r, new (.inl (j,node.retainedPacket (member j) r)) = live r)
    (cap : ℕ) (F : NativePacketPathFields n) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Mask v) (y : Outcomes v split tr R.π raw b) (s : Syn v) (bell : Fin 11 → BellLabel)
    (d : OriginalDecoderPauliTape v) (records : Use v) (tailReport : Tail v)
    (fallback : RegisterBasis v 3 → ℂ) (hFallback : nativePlainMass fallback = 1) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let P := R.originalCCZReplayBlock B hJobs j
    let column := R.originalCCZForestPaddedColumns member clear old j
    let done := R.originalCCZTreePrefix k j
    let tail := (cczTreeNodeOrder depth).drop ((cczTreeNodeOrdinal node).val+1)
    let ext := R.originalCCZForestTreeExternalKet B hJobs k member gates reports hSlots clear old order fresh retired blank j
    let ψ (a : Fin 14 → RegisterBasis v 3) := ∏ i : Fin 14, clear j (node.childSource i) (a i)
    let parent z i l := originalNodeArbitraryLocalParent split tr R.π cap F raw b q y s bell d z ψ i l
    let clean z i l := originalUnitParent (parent z i l) fallback
    P.TreeResidueSupported (member j) done (retired j) →
    ∀ Q : Matrix (Qubits n) (P.OriginalDecoderRetainedBasis node (member j)) ℂ,
    P.originalNodeFrontierBellSlice node (member j) gates reports B.keyDigits hSlots split tr R.π cap F raw b q y s bell d
      records tailReport Q live ψ column done tail (retired j) ext =
      ∑ z : OriginalDecoderLabelOutcomes R.π cap F bell, ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
        ∑ i' : Inactive v, ∑ l' : SyndromeRetiredBank v,
          (↑(nativePlainMass (parent z i' l')) : ℂ) • ∑ a : Alt v, amplitudeDensity
            (P.originalNodeFrontierAmbientOperator node (member j) split tr records tailReport Q i l a *ᵥ
              R.originalCCZForestSurvivorKet B hJobs member j node gates reports hSlots split tr clear new order fresh
                retired blank (clean z i' l') records tailReport i l) := by
  intro k P column done tail ext ψ parent clean hRet Q
  have hOrder := (R.originalCCZTreePrefix_next node (j := j)).1
  have hSlice := (P.originalNodeFrontierBellSlice_normalized node (member j) gates reports B.keyDigits hSlots
    split tr R.π cap F raw b q y s bell d records tailReport Q live ψ fallback hFallback column hOrder (retired j) ext hRet).2
  rw [hSlice]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun l' _ => ?_
  apply congrArg ((_ : ℂ) • ·)
  have hc := R.originalCCZForestPureKet_survivor B hJobs member j node gates reports hSlots split tr clear old new order fresh
    retired blank (clean z i' l') live hPad hLive records tailReport i l Q
  have hEnc : packetBankPadMatrix R.π live *ᵥ clean z i' l' = originalPaddedChildColumn R.π live (clean z i' l') := by
    funext a
    rw [packetBankPadMatrix_mulVec]
    rfl
  rw [hEnc]
  exact hc

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
