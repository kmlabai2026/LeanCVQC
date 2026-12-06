import Theorems.Lem_QSampVerif_ProtocolCCZOriginalControlSuffix
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalCCZLedgerPads
import Theorems.Lem_QSampVerif_ProtocolCCZHonestDecoderTerminal
import Theorems.Lem_QSampVerif_ProtocolTargetPublicCommands

set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 11300
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun.SuffixGeometryOn

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode Distillation RealCompilerLayout CCZGlobalPreparationLayout
open HNTest.NativeMeasurement FourRosterReplay
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Ledger {v d a : ℕ} (R : NativeCCZRun v d a) := Fin (cczRootJobIndices R.jobs).length

/-- The retained public members fix the actual target chart after the old private controls have been removed. -/
theorem selectedPhysicalInput_agree {ambient lam past : ℕ} {C : TargetCircuit}
    {R T : NativeCCZRun (V lam C) (D lam C) ambient}
    (B Q : TargetAcceptedLayout (V lam C) (D lam C) ambient lam C)
    (hJobsR : R.jobs = protocolPreparationJobs lam C) (hJobsT : T.jobs = protocolPreparationJobs lam C)
    (hDepth : 0 < D lam C) (s t : NativeCCZKeyState (V lam C))
    (hPlace : B.place = Q.place) (hRosterR : B.roster = R.roster) (hRosterT : Q.roster = T.roster)
    {slots : Set ℕ} (hp : R.OriginalBoundaryAgreement T past slots s t) :
    B.selectedPhysicalInput R hJobsR hDepth s = Q.selectedPhysicalInput T hJobsT hDepth t :=
  B.selectedPhysicalInput_eq_of_place Q R T hJobsR hJobsT hDepth s t hPlace hRosterR hRosterT
    (fun i => hp.members ((targetCCZRootIndexEquiv lam C i).val*cczDistillationNodes (D lam C)))

/-- Paired original Section 10 suffixes give exactly the same live magic-root pads
in the original target input, even when already consumed private controls and pad records differ. -/
theorem selectedPadInput_cczRoot_agree {ambient lam past : ℕ} {C : TargetCircuit}
    {R T : NativeCCZRun (V lam C) (D lam C) ambient} (h : R.SuffixGeometryOn T (past*cczDistillationNodeRounds))
    (B Q : TargetAcceptedLayout (V lam C) (D lam C) ambient lam C)
    (hJobsR : R.jobs = protocolPreparationJobs lam C) (hJobsT : T.jobs = protocolPreparationJobs lam C)
    (hDepth : 0 < D lam C) (s t : NativeCCZKeyState (V lam C))
    (initL initR : RegisterKeys (V lam C) (Width lam C)) (old : Ledger R → CCZPublicMembers (D lam C))
    (hp : R.OriginalBoundaryAgreement T past (R.boundaryPadSlots past old) s t)
    (hMember : ∀ j n, n ∈ R.originalCCZTreePrefix past j →
      cczStateMembers (j.val*cczDistillationNodes (D lam C)) s.verifierState n = old j n) :
    ∀ i : TargetCCZIndex lam C,
      ((B.selectedPadInput R hJobsR hDepth s initL).ccz i).1 = ((Q.selectedPadInput T hJobsT hDepth t initR).ccz i).1 := by
  intro i
  funext r
  apply (padComponents (Positions (V lam C))).injective
  let left := ((B.selectedPadInput R hJobsR hDepth s initL).ccz i).1
  let right := ((Q.selectedPadInput T hJobsT hDepth t initR).ccz i).1
  let j := targetOriginalCCZLedgerIndex R hJobsR i
  let k := targetOriginalCCZLedgerIndex T hJobsT i
  let P := R.rootAt j
  let U := T.rootAt k
  let first := j.val*cczDistillationNodes (D lam C)
  let root := cczTreeRoot hDepth
  have hIndex : h.otherRoot j = k := Fin.ext rfl
  have hL := (B.selectedPadInput_ccz R hJobsR hDepth s initL i).1 r
  have hR := (Q.selectedPadInput_ccz T hJobsT hDepth t initR i).1 r
  have hPadL := P.layout.targetCCZRootPad_eq_liveTreePad hDepth first s P.keyDigits r
  have hPadR := U.layout.targetCCZRootPad_eq_liveTreePad hDepth first t U.keyDigits r
  have hSame := h.targetRootPad_boundary hp j hDepth (hMember j) r
  rw [hIndex] at hSame
  change padComponents (Positions (V lam C)) (left r) = padComponents (Positions (V lam C)) (right r)
  exact hL.symm.trans (hPadL.trans (hSame.trans (hPadR.symm.trans hR)))

/-- Equal fresh target banks and paired final Section 10 states yield exactly the
same original target input at every initialized, H, and CCZ packet. -/
theorem selectedPadInput_agree {ambient lam past gates reports : ℕ} {C : TargetCircuit}
    {R T : NativeCCZRun (V lam C) (D lam C) ambient} (h : R.SuffixGeometryOn T (past*cczDistillationNodeRounds))
    (B Q : TargetAcceptedLayout (V lam C) (D lam C) ambient lam C)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ gates ∧ 3*k.resourceRows (V lam C) ≤ reports)
    (hJobsR : R.jobs = protocolPreparationJobs lam C) (hJobsT : T.jobs = protocolPreparationJobs lam C)
    (hRosterR : R.roster = B.roster) (hRosterT : T.roster = Q.roster)
    (hDepth : 0 < D lam C) (s t : NativeCCZKeyState (V lam C))
    (initL initR : RegisterKeys (V lam C) (Width lam C)) (old : Ledger R → CCZPublicMembers (D lam C))
    (hp : R.OriginalBoundaryAgreement T past (R.boundaryPadSlots past old) s t)
    (hMember : ∀ j n, n ∈ R.originalCCZTreePrefix past j →
      cczStateMembers (j.val*cczDistillationNodes (D lam C)) s.verifierState n = old j n) :
    let rL := (B.fourReplay gates reports hSlots).originalRosterKeyTape.1
    let rR := (Q.fourReplay gates reports hSlots).originalRosterKeyTape.1
    let e := targetOriginalFourPadBanksEquiv (V lam C) (D lam C) lam C
    let plansL := preparationRosterPlans (V lam C) (D lam C) B.bits B.perm (protocolPreparationJobs lam C) B.tapes
    let plansR := preparationRosterPlans (V lam C) (D lam C) Q.bits Q.perm (protocolPreparationJobs lam C) Q.tapes
    (e rL).1 = (e rR).1 →
    (∀ q : Fin (Width lam C), ∃ (L : PreparationLeafPlacement .zero (V lam C) B.base ambient B.sourceRounds plansL),
      B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
      initL q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation (V lam C))
        (L.distillationBank B.keys) 0 (D lam C) ⟨0,by decide⟩) →
    (∀ q : Fin (Width lam C), ∃ (L : PreparationLeafPlacement .zero (V lam C) Q.base ambient Q.sourceRounds plansR),
      Q.roster[q.val]? = some (distillationKeyRecords (L.distillationBank Q.keys)) ∧
      initR q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation (V lam C))
        (L.distillationBank Q.keys) 0 (D lam C) ⟨0,by decide⟩) →
    B.selectedPadInput R hJobsR hDepth s initL = Q.selectedPadInput T hJobsT hDepth t initR := by
  intro rL rR e plansL plansR hFresh hInitL hInitR
  have hK := funext (h.selectedPadInput_cczRoot_agree B Q hJobsR hJobsT hDepth s t initL initR old hp hMember)
  have hL := B.actualFourPadBanks_targetInput hSlots R hJobsR hRosterR hDepth s initL hInitL
  have hR := Q.actualFourPadBanks_targetInput hSlots T hJobsT hRosterT hDepth t initR hInitR
  exact hL.symm.trans ((congrArg₂ TargetOriginalFourPadBanks.targetInput hFresh hK).trans hR)

end
end QSampVerif.TriorthogonalCCZ.NativeCCZRun.SuffixGeometryOn
