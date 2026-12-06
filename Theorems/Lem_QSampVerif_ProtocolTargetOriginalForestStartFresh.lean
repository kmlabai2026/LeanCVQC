import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestStartProduct
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalCCZRoot
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalArbitraryCCZInput
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalLiveForestInput

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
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

variable {ambient lam gates reports : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout (V lam C) (D lam C) ambient lam C)
    (R : NativeCCZRun (V lam C) (D lam C) ambient)
    (hJobs : R.jobs = protocolPreparationJobs lam C)
    (hRoster : B.roster = R.roster) (hDepth : 0 < D lam C) (s : NativeCCZKeyState (V lam C))
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ gates ∧ 3*k.resourceRows (V lam C) ≤ reports)

/-- The actual private target order on the original CCZ gadgets. -/
def TargetAcceptedLayout.originalTargetCCZOrder (i : TargetCCZIndex lam C) : Fin 3 → Bool :=
  targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (FourRosterReplay.secrets B.tapes)

private theorem originalFreshCCZAuxPad_cast {v before depth : ℕ} {a b : List Str} (h : a = b)
    (A : TargetCCZAuxiliaryBank v before depth a) (p : TargetCCZAuxPacket) :
    let aux (L : List Str) (bank : TargetCCZAuxiliaryBank v before depth L) :=
      let o := bank.keyOrigin p
      nativePreparedPacketKeys o.kind v o.bank o.first o.height o.row
    aux b (cast (congrArg (TargetCCZAuxiliaryBank v before depth) h) A) = aux a A := by
  cases h
  rfl

include hRoster in
/-- The original Section 11 portion of a CCZ preparation interval is
exactly the future target supply in the same original pad table. -/
theorem originalCCZForestStart_targetFresh_ccz
    (hPerm : B.perm = flatTrapPermutation R.π)
    (initial : RegisterKeys (V lam C) (Width lam C)) (i : TargetCCZIndex lam C) (x : Qubits ambient) :
    let j := targetOriginalCCZRootEquiv R hJobs i
    let P := R.originalCCZReplayBlock B hJobs j
    let input := B.selectedPhysicalInput R hJobs hDepth s
    let key := B.selectedPadInput R hJobs hDepth s initial
    P.originalCCZIntervalTargetAux gates reports B.keyDigits hSlots x =
      targetCCZFreshResource R.π (B.originalTargetCCZOrder i)
        (padComponents (Positions (V lam C)) ∘ (key.ccz i).2) (input.auxiliary i) x := by
  intro j P input key
  let v := V lam C
  let depth := D lam C
  let root := R.rootAt j
  let order : Fin (Last lam C) → Fin 3 → Bool :=
    fun u => targetCCZSecretOrder (targetInstructionRosterBase lam C u.val) (FourRosterReplay.secrets B.tapes)
  obtain ⟨resources,support,hFrozen,_,_⟩ := targetFrozenResources_exists B R hJobs hRoster.symm hDepth s order
  obtain ⟨bank,_,_⟩ := targetFrozenResource_ccz_rootIndex i B R hJobs hDepth s (order i.val)
    (resources i.val) (support i.val) (hFrozen i.val)
  have hLayoutRoster : root.layout.roster = P.roster := root.rosterEq.trans
    (hRoster.symm.trans (B.originalCCZBlock_roster (hJobs.symm.trans root.jobsEq)).symm)
  let A : TargetCCZAuxiliaryBank v root.before.length depth P.roster :=
    cast (congrArg (TargetCCZAuxiliaryBank v root.before.length depth) hLayoutRoster) bank
  let aux (p : TargetCCZAuxPacket) :=
    let o := A.keyOrigin p
    nativePreparedPacketKeys o.kind v o.bank o.first o.height o.row
  have hAux : aux = padComponents (Positions v) ∘ (key.ccz i).2 := by
    funext p
    exact (originalFreshCCZAuxPad_cast hLayoutRoster bank p).trans ((B.selectedPadInput_ccz R hJobs hDepth s initial i).2 bank p)
  let first := j.val*cczDistillationNodes depth
  let retained := s.live (targetCCZRootPlacement P hDepth first s) (targetCCZRootOrigin P hDepth first s B.keyDigits)
  have hPlace : input.auxiliary i = P.targetUseFreshPlacement :=
    (B.selectedDecoderRoot_fromLedger R hJobs hRoster hDepth s initial i retained rfl).2.1
  obtain ⟨hStart,_⟩ := targetCCZRootIndex_run_bounds i R hJobs
  have hOrder : B.originalTargetCCZOrder i = targetCCZSecretOrder root.before.length (FourRosterReplay.secrets P.tapes) := by
    change targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (FourRosterReplay.secrets B.tapes) =
      targetCCZSecretOrder root.before.length (FourRosterReplay.secrets B.tapes)
    exact congrArg (fun u => targetCCZSecretOrder u (FourRosterReplay.secrets B.tapes)) hStart.symm
  have hPi : PreparationTreeKind.reportPerm v P.π = R.π := by
    change PreparationTreeKind.reportPerm v B.perm = R.π
    rw [hPerm]
    apply Equiv.ext
    intro p
    simp only [PreparationTreeKind.reportPerm,flatTrapPermutation,Equiv.trans_apply,Equiv.symm_apply_apply]
  have h := P.selectedCCZInterval_targetAux gates reports B.keyDigits hSlots A
    (targetCCZSecretOrder root.before.length (FourRosterReplay.secrets P.tapes))
    (P.targetSecretOrder_eq_originalJobSecret gates reports B.keyDigits hSlots) x
  change P.originalCCZIntervalTargetAux gates reports B.keyDigits hSlots x =
    targetCCZFreshResource (PreparationTreeKind.reportPerm v P.π)
      (targetCCZSecretOrder root.before.length (FourRosterReplay.secrets P.tapes)) aux P.targetUseFreshPlacement x at h
  rw [h,hPi,← hOrder,hAux,← hPlace]

end

end QSampVerif
