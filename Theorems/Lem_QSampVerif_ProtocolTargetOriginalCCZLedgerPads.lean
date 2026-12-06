import Theorems.Lem_QSampVerif_ProtocolTargetOriginalInternalCCZPadRecords

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 10300
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation TriorthogonalCCZ
open HNTest.NativeMeasurement FourRosterReplay
open scoped Classical BigOperators

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Internal (lam : ℕ) (C : TargetCircuit) := TargetOriginalFourInternalPackets (V lam C) (D lam C) lam C → Report (V lam C) × Report (V lam C)

variable {ambient lam : ℕ} {C : TargetCircuit} (R : NativeCCZRun (V lam C) (D lam C) ambient)

/-- The unrestricted physical pad table of all original Section 10 supplies, in the literal ledger order. -/
def TargetOriginalCCZLedgerPads : Type :=
  ∀ _ : Fin (cczRootJobIndices R.jobs).length, CCZTreeNode (D lam C) → CCZNodeAuxPacket → Pad (Positions (V lam C))

noncomputable instance : Fintype (TargetOriginalCCZLedgerPads R) := by
  classical
  letI : Fintype (Pad (Positions (V lam C))) := Fintype.ofEquiv _ (padComponents (Positions (V lam C)))
  letI : Fintype (CCZNodeAuxPacket → Pad (Positions (V lam C))) := Pi.instFintype
  letI : Fintype (CCZTreeNode (D lam C) → CCZNodeAuxPacket → Pad (Positions (V lam C))) := Pi.instFintype
  exact Pi.instFintype

private def originalCCZLedgerEquiv (hJobs : R.jobs = Jobs lam C) : TargetCCZIndex lam C ≃ Fin (cczRootJobIndices R.jobs).length :=
  (targetCCZRootIndexEquiv lam C).trans (finCongr (congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobs.symm))

/-- Reindex the original independent internal Four pads directly into the actual CCZ ledger. -/
def targetOriginalCCZLedgerPadEquiv (hJobs : R.jobs = Jobs lam C) :
    Internal lam C ≃ TargetOriginalCCZLedgerPads R :=
  (targetOriginalInternalCCZPadEquiv R hJobs).trans (Equiv.arrowCongr (originalCCZLedgerEquiv R hJobs) (Equiv.refl _))

private theorem targetOriginalCCZLedgerPadEquiv_apply (hJobs : R.jobs = Jobs lam C) (keys : Internal lam C)
    (i : TargetCCZIndex lam C) (node : CCZTreeNode (D lam C)) (p : CCZNodeAuxPacket) :
    targetOriginalCCZLedgerPadEquiv R hJobs keys (originalCCZLedgerEquiv R hJobs i) node p =
      targetOriginalInternalCCZPadEquiv R hJobs keys i node p := by
  change targetOriginalInternalCCZPadEquiv R hJobs keys
    ((originalCCZLedgerEquiv R hJobs).symm (originalCCZLedgerEquiv R hJobs i)) node p = _
  rw [Equiv.symm_apply_apply]

/-- Lower the original independent internal keys onto the literal bank consumed by the forest replay. -/
theorem TargetAcceptedLayout.actualFourPadBanks_cczLedger
    {gates reports : ℕ} (B : TargetAcceptedLayout (V lam C) (D lam C) ambient lam C)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ gates ∧ 3*k.resourceRows (V lam C) ≤ reports)
    (hJobs : R.jobs = Jobs lam C) :
    let raw := (B.fourReplay gates reports hSlots).originalRosterKeyTape.1
    let retained := (targetOriginalFourPadBanksEquiv (V lam C) (D lam C) lam C raw).2
    targetOriginalCCZLedgerPadEquiv R hJobs retained = R.originalCCZForestAux B hJobs := by
  intro raw retained
  funext j node p
  obtain ⟨i,rfl⟩ := (originalCCZLedgerEquiv R hJobs).surjective j
  rw [targetOriginalCCZLedgerPadEquiv_apply]
  exact B.actualFourPadBanks_internalCCZ hSlots R hJobs i node p

/-- The uniform retained Four average separates the original target pads and all actual CCZ node supply pads. -/
theorem targetOriginalFourCCZLedger_average {Y : Type} [AddCommMonoid Y] [Module ℂ Y]
    (hJobs : R.jobs = Jobs lam C) (read : TargetOriginalFourPadBanks (V lam C) lam C → TargetOriginalCCZLedgerPads R → Y) :
    let E := targetOriginalFourPadBanksEquiv (V lam C) (D lam C) lam C
    let A := targetOriginalCCZLedgerPadEquiv R hJobs
    (Fintype.card (TargetOriginalFourRootPads (V lam C) lam C) : ℂ)⁻¹ •
      ∑ p : TargetOriginalFourRootPads (V lam C) lam C, read (E p).1 (A (E p).2) =
        (Fintype.card (TargetOriginalFourPadBanks (V lam C) lam C) : ℂ)⁻¹ •
         ∑ b : TargetOriginalFourPadBanks (V lam C) lam C,
          (Fintype.card (TargetOriginalCCZLedgerPads R) : ℂ)⁻¹ • ∑ c : TargetOriginalCCZLedgerPads R, read b c := by
  intro E A
  rw [targetOriginalFourPadBanks_average (V lam C) (D lam C) lam C (fun b c => read b (A c))]
  apply congrArg ((_ : ℂ) • ·)
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.card_congr A,A.sum_comp (read b)]

end
end QSampVerif
