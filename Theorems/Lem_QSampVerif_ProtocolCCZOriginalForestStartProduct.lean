import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestStartGroups

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms HonestSourceEval TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
  (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
  (hJobs : R.jobs = protocolPreparationJobs lam C)

private abbrev Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev LeafColumns := R.Roots → Fin (14^depth) → RegisterBasis v 3 → ℂ

/-- The original initial clear factors, including every unopened leaf,
the actual Section 10 preparation orders, and every fresh target supply. -/
def originalCCZForestStartPreparedGroup (gates reports : ℕ)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (leaf : R.LeafColumns) (order : TargetCCZIndex lam C → Fin 3 → Bool) :
    (g : R.OriginalCCZForestStartGroup lam C) → (R.originalCCZForestStartRole g → Report v) → ℂ
  | .inl (.inl (j,l)) => leaf j l
  | .inl (.inr (j,n,a)) =>
      originalAuxRootBareColumn v ((R.originalCCZReplayBlock B hJobs j).auxOriginalOrder gates reports B.keyDigits hSlots n a) a
  | .inr a => originalTargetFreshClear order a

theorem originalCCZForestStartPreparedProduct_weight (member : R.Roots → CCZPublicMembers depth)
    (gates reports : ℕ)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (leaf : R.LeafColumns) (order : TargetCCZIndex lam C → Fin 3 → Bool)
    (hLeaf : ∀ j l, nativePlainMass (leaf j l) = 1) :
    nativePlainMass (R.originalCCZForestStartClearProduct member
      (R.originalCCZForestStartPreparedGroup B hJobs gates reports hSlots leaf order)) = 1 := by
  apply R.originalCCZForestStartClearProduct_weight
  rintro ((⟨j,l⟩|⟨j,n,a⟩)|a)
  · exact hLeaf j l
  · exact originalAuxRootBareColumn_weight v _ a
  · exact originalTargetFreshClear_weight order a

/-- Each ciphertext factor occupies its physical original start wire chart. -/
def originalCCZForestStartCipherGroup
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (leaf : R.LeafColumns) (order : TargetCCZIndex lam C → Fin 3 → Bool)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient)
    (pad : R.OriginalCCZForestSlot lam C → Pad (Positions v)) (x : Qubits ambient) :
    R.OriginalCCZForestStartGroup lam C → ℂ
  | .inl (.inl (j,l)) =>
      originalPaddedChildColumn R.π (fun r => pad (.inl (j,.inl (l,r)))) (leaf j l)
        (fun r => (R.originalCCZReplayBlock B hJobs j).decoderPacketReport x (.inl (l,r)))
  | .inl (.inr (j,n,a)) => (R.originalCCZReplayBlock B hJobs j).auxRootColumn gates reports B.keyDigits hSlots n a x
  | .inr a => originalTargetFreshCipher R.π order a
      (fun r => pad (.inr (originalTargetFreshGroupEquiv lam C ⟨a,r⟩)))
      (fun r p => packetBit (x (fresh (originalTargetFreshGroupEquiv lam C ⟨a,r⟩,finProdFinEquiv p))))

/-- Reading the canonical original start chart under its live pad
gives exactly the product of the separately prepared original groups. -/
theorem originalCCZForestStartPreparedProduct_cipher
    (hRoster : B.roster = R.roster) (hPerm : B.perm = flatTrapPermutation R.π)
    (member : R.Roots → CCZPublicMembers depth)
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (leaf : R.LeafColumns) (order : TargetCCZIndex lam C → Fin 3 → Bool)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient)
    (hFresh : ∀ j : R.Roots, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs j).place))
    (pad : R.OriginalCCZForestSlot lam C → Pad (Positions v))
    (hAux : ∀ (j : R.Roots) n (p : CCZNodeAuxPacket), pad (.inl (j,.inr (n,p))) =
      (R.originalCCZReplayBlock B hJobs j).originalPacketPad (.inr (n,p)) B.keyDigits)
    (x : Qubits ambient) :
    let geom := R.originalCCZForestPlace B hJobs hRoster fresh hFresh
    let q := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C 0 member)
    let E := R.originalCCZForestStartIndex (lam := lam) (C := C) member
    let k r := pad (R.originalCCZForestStartGroupEquiv (E.symm r))
    let φ := R.originalCCZForestStartClearProduct member
      (R.originalCCZForestStartPreparedGroup B hJobs gates reports hSlots leaf order)
    (packetBankPadMatrix R.π k *ᵥ φ) (ambientPacketBasis q x).1 =
      ∏ a, R.originalCCZForestStartCipherGroup B hJobs gates reports hSlots leaf order fresh pad x a := by
  intro geom q E k φ
  let Group := R.OriginalCCZForestStartGroup lam C
  let A := R.originalCCZForestStartRole (lam := lam) (C := C)
  let ψ := R.originalCCZForestStartPreparedGroup B hJobs gates reports hSlots leaf order
  have hKey (a : Σ g : Group, A g) : k (E a) = pad (R.originalCCZForestStartGroupEquiv a) :=
    congrArg (fun y => pad (R.originalCCZForestStartGroupEquiv y)) (E.symm_apply_apply a)
  have hWord (a : Σ g : Group, A g) :
      (ambientPacketBasis q x).1 (E a) = fun p =>
        packetBit (x (geom (R.originalCCZForestStartGroupEquiv a,finProdFinEquiv p))) := by
    funext p
    rw [ambientPacketBasis_used,R.originalCCZForestStartIndex_wire member]
  have hCode (j : R.Roots) : PreparationTreeKind.reportPerm v (R.originalCCZReplayBlock B hJobs j).π = R.π := by
    change PreparationTreeKind.reportPerm v B.perm = R.π
    rw [hPerm]
    apply Equiv.ext
    intro p
    simp only [PreparationTreeKind.reportPerm,flatTrapPermutation,Equiv.trans_apply,Equiv.symm_apply_apply]
  change (packetBankPadMatrix R.π k *ᵥ R.originalCCZForestStartClearProduct member ψ)
      (ambientPacketBasis q x).1 = _
  rw [R.originalCCZForestStartClearProduct_pad member]
  apply Finset.prod_congr rfl
  intro g _
  change ((packetBankPadMatrix R.π (fun r => k (E ⟨g,r⟩))) *ᵥ ψ g) (fun r => (ambientPacketBasis q x).1 (E ⟨g,r⟩)) = _
  simp only [hKey,hWord]
  rcases g with (⟨j,l⟩|⟨j,n,a⟩)|a
  · rw [packetBankPadMatrix_mulVec]
    rfl
  · let P := R.originalCCZReplayBlock B hJobs j
    let p (r : Fin a.kind.logicalWires) := P.originalPacketPad (.inr (n,a.nodePacket r)) B.keyDigits
    let word (r : Fin a.kind.logicalWires) := P.auxPacketBasis n x (a.nodePacket r)
    let clear := originalAuxRootBareColumn v (P.auxOriginalOrder gates reports B.keyDigits hSlots n a) a
    have hk : (fun r : Fin a.kind.logicalWires => pad (.inl (j,.inr (n,a.nodePacket r)))) = p :=
      funext fun r => hAux j n (a.nodePacket r)
    change (packetBankPadMatrix R.π (fun r => pad (.inl (j,.inr (n,a.nodePacket r)))) *ᵥ clear) word =
      P.auxRootColumn gates reports B.keyDigits hSlots n a x
    rw [hk,← hCode j]
    exact (P.originalAuxRootColumn_packetPad gates reports B.keyDigits hSlots n a x).symm
  · exact originalTargetFreshClear_pad R.π order a _ _

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
