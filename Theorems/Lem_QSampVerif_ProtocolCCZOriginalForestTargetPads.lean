import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestBoundaryAgreement
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestTerminalPads
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalLiveForestInput
import Theorems.Lem_QSampVerif_ProtocolTargetRetainedFourBank

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 13000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open Distillation TrapCode CCZInjection CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length

/-- The uniform terminal occupied pad table agrees with every actual
initialized, fresh, and retained CCZ pad read by the original target
on its completed boundary witness. -/
theorem selectedPadInput_eq_of_terminal
    {ambient lam start gates reports : ℕ} {C : TargetCircuit} {Vfy : ClassicalVerifier} {x : Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (R : NativeCCZRun (V lam C) (D lam C) ambient) (member : Roots R → CCZPublicMembers (D lam C))
    (L : OriginalCCZPhysicalBoundaryFamily R member R.nodes Vfy x start gates reports split tracks lam C)
    (hDepth : 0 < D lam C) (hSlots : ∀ k : PreparationTreeKind,
      6*k.resourceRows (V lam C) ≤ gates ∧ 3*k.resourceRows (V lam C) ≤ reports)
    (p : R.originalCCZForestSlots lam C R.nodes member → Pad (Positions (V lam C)))
    (initial : RegisterKeys (V lam C) (Width lam C)) :
    let W := L.witness p
    let B := W.layout
    let plans := preparationRosterPlans (V lam C) (D lam C) B.bits B.perm (Jobs lam C) B.tapes
    let bank := (targetOriginalFourPadBanksEquiv (V lam C) (D lam C) lam C
      (B.fourReplay gates reports hSlots).originalRosterKeyTape.1).1
    L.fresh p = targetOriginalFreshPacketPadEquiv (V lam C) lam C bank →
    (∀ q : Fin (Width lam C), ∃ K : PreparationLeafPlacement .zero (V lam C) B.base ambient B.sourceRounds plans,
      B.roster[q.val]? = some (distillationKeyRecords (K.distillationBank B.keys)) ∧
      initial q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation (V lam C))
        (K.distillationBank B.keys) 0 (D lam C) ⟨0,by decide⟩) →
    B.selectedPadInput W.run W.jobs hDepth W.seed initial =
      R.targetOriginalCCZForestTerminalPadEquiv L.originalJobs hDepth member p := by
  intro W B plans bank hFresh hKeys
  let key := B.selectedPadInput W.run W.jobs hDepth W.seed initial
  let canonical := R.targetOriginalCCZForestTerminalPadEquiv L.originalJobs hDepth member p
  let slots := R.targetOriginalCCZForestTerminalSlotsEquiv L.originalJobs hDepth member
  let E := targetOriginalFreshPacketPadEquiv (V lam C) lam C
  let J := targetOriginalRetainedPadInputEquiv (V lam C) lam C
  have hBanks : canonical.originalFreshBanks = bank := by
    apply E.injective
    funext a
    let here : R.originalCCZForestSlots lam C R.nodes member := ⟨.inr a,trivial⟩
    have hHere : slots (.inl a) = here := Subtype.ext rfl
    have hRead : E canonical.originalFreshBanks a = p (slots (.inl a)) :=
      R.targetOriginalCCZForestTerminalPadEquiv_fresh L.originalJobs hDepth member p a
    exact hRead.trans ((congrArg p hHere).trans
      ((L.freshKey_of_pad R member p a).symm.trans (congrFun hFresh a)))
  have hRoot (i : TargetCCZIndex lam C) : (canonical.ccz i).1 = (key.ccz i).1 := by
    let j := targetOriginalCCZRootEquiv R L.originalJobs i
    let k := targetOriginalCCZRootEquiv W.run W.jobs i
    let hJobs := L.originalJobs.trans W.jobs.symm
    let root := cczTreeRoot hDepth
    let first := k.val*cczDistillationNodes (D lam C)
    let actual := cczStateMembers (depth := D lam C) first W.seed.verifierState
    let block := W.run.originalCCZReplayBlock B W.jobs k
    let live (r : Fin 3) := block.liveTreePad B.keyDigits W.seed (root.retainedPacket actual r)
    have hIndex : R.originalCCZRootIndexEquiv W.run hJobs j = k := Fin.ext rfl
    have hN := R.literalForestNodeEquiv_of_jobs W.run hJobs j root
    have hDone := (R.literalForestNodeEquiv (j,root)).isLt
    have hSelected : W.member k root = member j root := by
      have h := L.selected p j root hDone
      rwa [hIndex] at h
    have hUsed : (W.run.literalForestNodeEquiv (k,root)).val < R.nodes := by
      rw [← hIndex,hN]
      exact hDone
    have hActual : actual root = member j root := (W.frontier.usedMembers k root hUsed).trans hSelected
    have hRaw (r : Fin 3) : W.seed.live (targetCCZRootPlacement block hDepth first W.seed)
        (targetCCZRootOrigin block hDepth first W.seed B.keyDigits) r = live r :=
      block.targetCCZRootPad_eq_liveTreePad hDepth first W.seed B.keyDigits r
    have hChart := B.selectedDecoderRoot_fromLedger W.run W.jobs W.roster hDepth W.seed initial i live (funext hRaw)
    have hKey : padComponents (Positions (V lam C)) ∘ (key.ccz i).1 = live := hChart.2.2
    funext r
    apply (padComponents (Positions (V lam C))).injective
    let here := slots (.inr (i,r))
    have hRead : padComponents (Positions (V lam C)) ((canonical.ccz i).1 r) = p here :=
      R.targetOriginalCCZForestTerminalPadEquiv_magic L.originalJobs hDepth member p i r
    have hPad : W.physicalPad (L.fresh p) (.inl (k,root.retainedPacket (member j) r)) = p here := by
      have h := L.pad p here
      change W.physicalPad (L.fresh p) (.inl (R.originalCCZRootIndexEquiv W.run hJobs j,root.retainedPacket (member j) r)) = p here at h
      rwa [hIndex] at h
    have hPacket : root.retainedPacket (member j) r = root.retainedPacket actual r := by
      unfold CCZTreeNode.retainedPacket
      rw [hActual]
    have hLive : W.physicalPad (L.fresh p) (.inl (k,root.retainedPacket (member j) r)) = live r :=
      congrArg (block.liveTreePad B.keyDigits W.seed) hPacket
    exact hRead.trans (hPad.symm.trans (hLive.trans (congrFun hKey r).symm))
  have hInput : bank.targetInput (fun i => (key.ccz i).1) = key :=
    B.actualFourPadBanks_targetInput hSlots W.run W.jobs W.roster.symm hDepth W.seed initial hKeys
  have hRoots : (fun i : TargetCCZIndex lam C => (canonical.ccz i).1) = fun i => (key.ccz i).1 :=
    funext hRoot
  have hBoth := congrArg₂ (fun f k => f.targetInput k) hBanks hRoots
  exact hInput.symm.trans (hBoth.symm.trans (J.apply_symm_apply canonical))

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
