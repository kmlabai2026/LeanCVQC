import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestStartFresh
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalCleanFourInput

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 15500
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation TriorthogonalCCZ CCZInjection
open HNTest.NativeMeasurement CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C

variable {ambient lam gates reports : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout (V lam C) (D lam C) ambient lam C)
    (R : NativeCCZRun (V lam C) (D lam C) ambient)
    (hJobs : R.jobs = Jobs lam C)
    (hRoster : B.roster = R.roster) (hDepth : 0 < D lam C) (s : NativeCCZKeyState (V lam C))
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ gates ∧ 3*k.resourceRows (V lam C) ≤ reports)

private theorem originalCCZForestFreshHadamard_column
    (initial : RegisterKeys (V lam C) (Width lam C))
    (order : Fin (Last lam C) → Fin 3 → Bool) (i : TargetHadamardIndex lam C)
    (resource : QState ambient) (support : Set (Fin ambient))
    (hFrozen : TargetFrozenResourceAt i.val B R hJobs hDepth s (order i.val) resource support)
    (x : Qubits ambient) :
    let input := B.selectedPhysicalInput R hJobs hDepth s
    let k := (B.selectedPadInput R hJobs hDepth s initial).hadamard i
    resource x = encryptedHadamardResource (V lam C) R.π (padComponents _ k.1) (padComponents _ k.2)
      (fun w => packetBit (x (input.hadamard i (0,finProdFinEquiv w))))
      (fun w => packetBit (x (input.hadamard i (1,finProdFinEquiv w)))) := by
  intro input k
  have hGate := targetHadamardOperand_gate i
  rcases hFrozen with ⟨q,h,pads,_,hRes,hKeys⟩ | ⟨op,h,_,_,_⟩
  · have he : q = targetHadamardOperand i := RealInstr.h.inj (h.symm.trans hGate)
    subst q
    let place := (targetHadamardResourceAddress (V lam C) (D lam C) lam C i.val
      (targetHadamardOperand i) hGate).trans B.place
    obtain ⟨L,_,_,_,hRoster,_⟩ := targetHadamardFromAcceptedRoster (V lam C) (D lam C) B.bits B.base ambient B.sourceRounds
      lam C B.perm B.tapes B.keys B.tapesLength B.dataFits B.keysFit i.val (targetHadamardOperand i) hGate
    have hPads := B.selectedPadInput_hadamard R hJobs hDepth s initial i L hRoster
    have k0 : padComponents _ k.1 = pads 0 := hPads.1.trans (hKeys L hRoster 0).symm
    have k1 : padComponents _ k.2 = pads 1 := hPads.2.trans (hKeys L hRoster 1).symm
    have hPlace : input.hadamard i = place :=
      B.selectedPhysicalInput_hadamard R hJobs hDepth s i.val (targetHadamardOperand i) hGate
    change ∀ z : Qubits ambient, resource z = encryptedHadamardResource (V lam C) R.π (pads 0) (pads 1)
      ((ambientPacketBasis place z).1 0) ((ambientPacketBasis place z).1 1) at hRes
    rw [hRes x,k0,k1,hPlace]
    congr 1 <;> funext w <;> rw [ambientPacketBasis_used]
  · rw [hGate] at h
    contradiction

private theorem originalCCZForestStart_freshCCZ_column
    (bank : TargetOriginalFourPadBanks (V lam C) lam C) (i : TargetCCZIndex lam C) (x : Qubits ambient) :
    let fresh := targetOriginalFreshPacketPlacement B R hJobs hRoster hDepth s
    let a : OriginalTargetFreshGroup lam C := .inr i
    let k := targetOriginalFreshPacketPadEquiv (V lam C) lam C bank
    originalTargetFreshCipher R.π B.originalTargetCCZOrder a
      (fun r => k (originalTargetFreshGroupEquiv lam C ⟨a,r⟩))
      (fun r w => packetBit (x (fresh (originalTargetFreshGroupEquiv lam C ⟨a,r⟩,finProdFinEquiv w)))) =
      targetCCZFreshResource R.π (B.originalTargetCCZOrder i)
        (fun p => padComponents (Positions (V lam C)) (bank.2 (i,p)))
        ((B.selectedPhysicalInput R hJobs hDepth s).auxiliary i) x := rfl

/-- The original selected Four zero/H factors are precisely their
groups of the full initial forest ket. -/
theorem originalCCZForestStart_targetFresh_four
    (hPerm : B.perm = flatTrapPermutation R.π)
    (initial : RegisterKeys (V lam C) (Width lam C)) (x : Qubits ambient) :
    let F := B.fourReplay gates reports hSlots
    let plans := preparationRosterPlans (V lam C) (D lam C) B.bits B.perm (Jobs lam C) B.tapes
    let bank := (targetOriginalFourPadBanksEquiv (V lam C) (D lam C) lam C F.originalRosterKeyTape.1).1
    let fresh := targetOriginalFreshPacketPlacement B R hJobs hRoster hDepth s
    let k := targetOriginalFreshPacketPadEquiv (V lam C) lam C bank
    (∀ q : Fin (Width lam C), ∃ (L : PreparationLeafPlacement .zero (V lam C) B.base ambient B.sourceRounds plans),
      B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
      initial q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation (V lam C))
        (L.distillationBank B.keys) 0 (D lam C) ⟨0,by decide⟩) →
    forestSelectedProduct F.originalWirePlacement
      (fun a => a ∈ Set.range (targetOriginalFourRoots (V lam C) (D lam C) lam C)) F.preparedLeaf x =
        ∏ a : Fin (Width lam C) ⊕ TargetHadamardIndex lam C,
          originalTargetFreshCipher R.π B.originalTargetCCZOrder (.inl a)
            (fun r => k (originalTargetFreshGroupEquiv lam C ⟨.inl a,r⟩))
            (fun r w => packetBit (x (fresh (originalTargetFreshGroupEquiv lam C ⟨.inl a,r⟩,finProdFinEquiv w)))) := by
  intro F plans bank fresh k hInitial
  let v := V lam C
  let depth := D lam C
  let order : Fin (Last lam C) → Fin 3 → Bool :=
    fun u => targetCCZSecretOrder (targetInstructionRosterBase lam C u.val) (FourRosterReplay.secrets B.tapes)
  let input := B.selectedPhysicalInput R hJobs hDepth s
  let selected := B.selectedPadInput R hJobs hDepth s initial
  obtain ⟨resources,support,hFrozen,_,_⟩ := targetFrozenResources_exists B R hJobs hRoster.symm hDepth s order
  have hPads : bank.targetInput (fun i => (selected.ccz i).1) = selected :=
    B.actualFourPadBanks_targetInput hSlots R hJobs hRoster.symm hDepth s initial hInitial
  have hProd := targetOriginalFourProduct B hSlots R hJobs hDepth s order initial resources support
    hPerm hInitial hFrozen x
  rw [hProd,Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro q _
    have hKey : padComponents (Positions v) (bank.1.1 q) = initial q := by
      have hw := congrArg (fun p : TargetPhysicalPadInput v lam C => p.initial q) hPads
      change bank.1.1 q = (padComponents (Positions v)).symm (initial q) at hw
      exact (congrArg (padComponents (Positions v)) hw).trans (Equiv.apply_symm_apply _ _)
    let place := (targetInitialLiveGeometry v depth lam C).place.trans B.place
    change cipherBasis v R.π (initial q) false ((ambientPacketBasis place x).1 q) =
      cipherBasis v R.π (padComponents (Positions v) (bank.1.1 q)) false
        (fun w => packetBit (x (place (q,finProdFinEquiv w))))
    rw [hKey]
    apply congrArg (cipherBasis v R.π (initial q) false)
    funext w
    exact ambientPacketBasis_used place x q w
  · apply Finset.prod_congr rfl
    intro i _
    have hKey : bank.1.2 i = selected.hadamard i :=
      congrArg (fun p : TargetPhysicalPadInput v lam C => p.hadamard i) hPads
    change resources i.val x = encryptedHadamardResource v R.π (padComponents _ (bank.1.2 i).1)
      (padComponents _ (bank.1.2 i).2)
      (fun w => packetBit (x (input.hadamard i (0,finProdFinEquiv w))))
      (fun w => packetBit (x (input.hadamard i (1,finProdFinEquiv w))))
    rw [hKey]
    exact originalCCZForestFreshHadamard_column B R hJobs hDepth s initial order i (resources i.val)
      (support i.val) (hFrozen i.val) x

/-- The complete target-only supply inside one original CCZ interval
belongs to its own fresh group with the exact original pad projection. -/
theorem originalCCZForestStart_targetFresh_bank_ccz
    (hPerm : B.perm = flatTrapPermutation R.π)
    (initial : RegisterKeys (V lam C) (Width lam C)) (i : TargetCCZIndex lam C) (x : Qubits ambient) :
    let F := B.fourReplay gates reports hSlots
    let plans := preparationRosterPlans (V lam C) (D lam C) B.bits B.perm (Jobs lam C) B.tapes
    let bank := (targetOriginalFourPadBanksEquiv (V lam C) (D lam C) lam C F.originalRosterKeyTape.1).1
    let fresh := targetOriginalFreshPacketPlacement B R hJobs hRoster hDepth s
    let k := targetOriginalFreshPacketPadEquiv (V lam C) lam C bank
    let a : OriginalTargetFreshGroup lam C := .inr i
    (∀ q : Fin (Width lam C), ∃ (L : PreparationLeafPlacement .zero (V lam C) B.base ambient B.sourceRounds plans),
      B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
      initial q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation (V lam C))
        (L.distillationBank B.keys) 0 (D lam C) ⟨0,by decide⟩) →
    (R.originalCCZReplayBlock B hJobs (targetOriginalCCZRootEquiv R hJobs i)).originalCCZIntervalTargetAux
      gates reports B.keyDigits hSlots x =
      originalTargetFreshCipher R.π B.originalTargetCCZOrder a
        (fun r => k (originalTargetFreshGroupEquiv lam C ⟨a,r⟩))
        (fun r w => packetBit (x (fresh (originalTargetFreshGroupEquiv lam C ⟨a,r⟩,finProdFinEquiv w)))) := by
  intro F plans bank fresh k a hInitial
  let selected := B.selectedPadInput R hJobs hDepth s initial
  have hPads : bank.targetInput (fun i => (selected.ccz i).1) = selected :=
    B.actualFourPadBanks_targetInput hSlots R hJobs hRoster.symm hDepth s initial hInitial
  have hAux : (fun p => padComponents (Positions (V lam C)) (bank.2 (i,p))) =
      padComponents (Positions (V lam C)) ∘ (selected.ccz i).2 := by
    exact congrArg (fun p : TargetPhysicalPadInput (V lam C) lam C => padComponents (Positions (V lam C)) ∘ (p.ccz i).2) hPads
  have h := originalCCZForestStart_targetFresh_ccz B R hJobs hRoster hDepth s hSlots hPerm initial i x
  have hFresh := originalCCZForestStart_freshCCZ_column B R hJobs hRoster hDepth s bank i x
  rw [hAux] at hFresh
  exact h.trans hFresh.symm

end

end QSampVerif
