import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestOutsideGroups
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestClearInvariant
import Theorems.Lem_QSampVerif_CCZNativeOriginalFutureAuxColumns
import Theorems.Lem_QSampVerif_CCZNativeOriginalBottomNodeInput

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 9500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical Matrix

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
  (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
  (hJobs : R.jobs = protocolPreparationJobs lam C)

private abbrev Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev Clear := R.Roots → MagicSource depth → RegisterBasis v 3 → ℂ

/-- The exact normalized prepared factors outside the current node.
Prior arbitrary parents use their own carried normalized columns.
Every unopened resource uses its original preparation order. -/
noncomputable def originalCCZForestPreparedOutsideGroup
    (member : R.Roots → CCZPublicMembers depth) (j : R.Roots) (node : CCZTreeNode depth)
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : R.Clear) (order : TargetCCZIndex lam C → Fin 3 → Bool) :
    (g : R.OriginalCCZForestOutsideGroup (lam := lam) (C := C) member j node) →
      (R.originalCCZForestOutsideRole g → Report v) → ℂ
  | .inl (.inl ⟨i,a⟩) => clear i a.1
  | .inl (.inr ⟨i,n,a⟩) =>
      originalAuxRootBareColumn v ((R.originalCCZReplayBlock B hJobs i).auxOriginalOrder gates reports B.keyDigits hSlots n.1 a) a
  | .inr a => originalTargetFreshClear order a

/-- The full future physical pad average has unit clear mass at every
original forest cut, for each code and previous clear row. -/
theorem originalCCZForestPreparedOutsideProduct_weight
    (member : R.Roots → CCZPublicMembers depth) (j : R.Roots) (node : CCZTreeNode depth)
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : R.Clear) (order : TargetCCZIndex lam C → Fin 3 → Bool) (leaf : R.Roots → Fin (14^depth) → Bool)
    (hClear : R.OriginalCCZForestClearInvariant leaf (R.literalForestNodeEquiv (j,node)).val clear) :
    nativePlainMass (R.originalCCZForestOutsideClearProduct member j node
      (R.originalCCZForestPreparedOutsideGroup B hJobs member j node gates reports hSlots clear order)) = 1 := by
  apply R.originalCCZForestOutsideClearProduct_weight
  rintro ((⟨i,a⟩|⟨i,n,a⟩)|a)
  · change nativePlainMass (clear i a.1) = 1
    exact (hClear i a.1 a.2.1).1
  · change nativePlainMass (originalAuxRootBareColumn v
      ((R.originalCCZReplayBlock B hJobs i).auxOriginalOrder gates reports B.keyDigits hSlots n.1 a) a) = 1
    exact originalAuxRootBareColumn_weight v _ a
  · change nativePlainMass (originalTargetFreshClear order a) = 1
    exact originalTargetFreshClear_weight order a

/-- The outside factors are read on actual original physical wires,
including raw child pads from earlier completed nodes and the future
prepared supplies. -/
noncomputable def originalCCZForestOutsideCipherGroup
    (member : R.Roots → CCZPublicMembers depth) (j : R.Roots) (node : CCZTreeNode depth)
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : R.Clear) (order : TargetCCZIndex lam C → Fin 3 → Bool)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient)
    (pad : R.OriginalCCZForestSlot lam C → Pad (Positions v)) (x : Qubits ambient) :
    R.OriginalCCZForestOutsideGroup (lam := lam) (C := C) member j node → ℂ
  | .inl (.inl ⟨i,a⟩) =>
      originalPaddedChildColumn R.π (fun r => pad (.inl (i,a.1.packet (member i) r))) (clear i a.1)
        (fun r => (R.originalCCZReplayBlock B hJobs i).decoderPacketReport x (a.1.packet (member i) r))
  | .inl (.inr ⟨i,n,a⟩) => (R.originalCCZReplayBlock B hJobs i).auxRootColumn gates reports B.keyDigits hSlots n.1 a x
  | .inr a => originalTargetFreshCipher R.π order a
      (fun r => pad (.inr (originalTargetFreshGroupEquiv lam C ⟨a,r⟩)))
      (fun r p => packetBit (x (fresh (originalTargetFreshGroupEquiv lam C ⟨a,r⟩,finProdFinEquiv p))))

/-- Exactly the original padded outside physical product is supplied
by the whole-forest pad at the current cut. -/
theorem originalCCZForestPreparedOutsideProduct_cipher
    (hRoster : B.roster = R.roster) (hPerm : B.perm = flatTrapPermutation R.π)
    (member : R.Roots → CCZPublicMembers depth) (j : R.Roots) (node : CCZTreeNode depth)
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : R.Clear) (order : TargetCCZIndex lam C → Fin 3 → Bool)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient)
    (hFresh : ∀ i : R.Roots, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs i).place))
    (pad : R.OriginalCCZForestSlot lam C → Pad (Positions v))
    (hAux : ∀ (i : R.Roots) n, n ∈ R.originalCCZTreeRest (R.literalForestNodeEquiv (j,node)).val i →
      ∀ p : CCZNodeAuxPacket, pad (.inl (i,.inr (n,p))) =
        (R.originalCCZReplayBlock B hJobs i).originalPacketPad (.inr (n,p)) B.keyDigits)
    (x : Qubits ambient) :
    let J := R.OriginalCCZForestOutside (lam := lam) (C := C) member j node
    let geom := R.originalCCZForestPlace B hJobs hRoster fresh hFresh
    let q := R.originalCCZForestPlaceOn geom J
    let E := R.originalCCZForestOutsideGroupIndex (lam := lam) (C := C) member j node
    let k r := pad (R.originalCCZForestOutsideGroupSlot (E.symm r))
    let φ := R.originalCCZForestOutsideClearProduct member j node
      (R.originalCCZForestPreparedOutsideGroup B hJobs member j node gates reports hSlots clear order)
    (packetBankPadMatrix R.π k *ᵥ φ) (ambientPacketBasis q x).1 =
      ∏ a, R.originalCCZForestOutsideCipherGroup B hJobs member j node gates reports hSlots clear order fresh pad x a := by
  intro J geom q E k φ
  let Group := R.OriginalCCZForestOutsideGroup (lam := lam) (C := C) member j node
  let A := R.originalCCZForestOutsideRole (lam := lam) (C := C) (member := member) (j := j) (node := node)
  let ψ := R.originalCCZForestPreparedOutsideGroup B hJobs member j node gates reports hSlots clear order
  have hKey (a : Σ g : Group, A g) : k (E a) = pad (R.originalCCZForestOutsideGroupSlot a) :=
    congrArg (fun y => pad (R.originalCCZForestOutsideGroupSlot y)) (E.symm_apply_apply a)
  have hWord (a : Σ g : Group, A g) :
      (ambientPacketBasis q x).1 (E a) = fun p =>
        packetBit (x (geom (R.originalCCZForestOutsideGroupSlot a,finProdFinEquiv p))) := by
    funext p
    rw [ambientPacketBasis_used,R.originalCCZForestOutsideGroupIndex_wire member j node]
  have hCode (i : R.Roots) : PreparationTreeKind.reportPerm v (R.originalCCZReplayBlock B hJobs i).π = R.π := by
    change PreparationTreeKind.reportPerm v B.perm = R.π
    rw [hPerm]
    apply Equiv.ext
    intro p
    simp only [PreparationTreeKind.reportPerm,flatTrapPermutation,Equiv.trans_apply,Equiv.symm_apply_apply]
  change (packetBankPadMatrix R.π k *ᵥ R.originalCCZForestOutsideClearProduct member j node ψ)
      (ambientPacketBasis q x).1 = _
  rw [R.originalCCZForestOutsideClearProduct_pad member j node]
  apply Finset.prod_congr rfl
  intro g _
  change ((packetBankPadMatrix R.π (fun r => k (E ⟨g,r⟩))) *ᵥ ψ g) (fun r => (ambientPacketBasis q x).1 (E ⟨g,r⟩)) = _
  simp only [hKey,hWord]
  rcases g with (⟨i,a⟩|⟨i,n,a⟩)|a
  · rw [packetBankPadMatrix_mulVec]
    rfl
  · let P := R.originalCCZReplayBlock B hJobs i
    let p (r : Fin a.kind.logicalWires) := P.originalPacketPad (.inr (n.1,a.nodePacket r)) B.keyDigits
    let word (r : Fin a.kind.logicalWires) := P.auxPacketBasis n.1 x (a.nodePacket r)
    let clear := originalAuxRootBareColumn v (P.auxOriginalOrder gates reports B.keyDigits hSlots n.1 a) a
    have hk : (fun r : Fin a.kind.logicalWires => pad (.inl (i,.inr (n.1,a.nodePacket r)))) = p :=
      funext fun r => hAux i n.1 n.2.1 (a.nodePacket r)
    change (packetBankPadMatrix R.π (fun r => pad (.inl (i,.inr (n.1,a.nodePacket r)))) *ᵥ clear) word =
      P.auxRootColumn gates reports B.keyDigits hSlots n.1 a x
    rw [hk,← hCode i]
    exact (P.originalAuxRootColumn_packetPad gates reports B.keyDigits hSlots n.1 a x).symm
  · exact originalTargetFreshClear_pad R.π order a _ _

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
