import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureKet
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestStartFour
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestTerminalReference
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalLiveForestReadout
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalArbitraryCCZRoot

set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 15200
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open HNTest.NativeMeasurement RealCompilerLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length

variable {ambient lam gates reports : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (V lam C) (D lam C) ambient)
    (B : TargetAcceptedLayout (V lam C) (D lam C) ambient lam C)
    (hJobs : R.jobs = Jobs lam C)
    (hRoster : B.roster = R.roster) (hDepth : 0 < D lam C) (s : NativeCCZKeyState (V lam C))
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ gates ∧ 3*k.resourceRows (V lam C) ≤ reports)

private abbrev Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev Clear := R.Roots → MagicSource (D lam C) → RegisterBasis (V lam C) 3 → ℂ

private theorem originalCCZForestPureTarget_root
    (member : R.Roots → CCZPublicMembers (D lam C)) (clear : R.Clear)
    (pad : R.OriginalCCZForestSlot lam C → Pad (Positions (V lam C)))
    (j : R.Roots) (x : Qubits ambient)
    (hMember : member j (cczTreeRoot hDepth) =
      cczStateMembers (j.val*cczDistillationNodes (D lam C)) s.verifierState (cczTreeRoot hDepth))
    (hClear : clear j (.inr (cczTreeRoot hDepth)) =
      authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))
    (hPad : ∀ r : Fin 3, pad (.inl (j,(cczTreeRoot hDepth).retainedPacket (member j) r)) =
      (R.originalCCZReplayBlock B hJobs j).liveTreePad B.keyDigits s ((cczTreeRoot hDepth).retainedPacket (member j) r)) :
    R.originalCCZForestTreeKet B hJobs R.nodes member gates reports hSlots clear pad j x =
      targetOriginalLiveForestRootColumn B R hJobs hDepth s j x := by
  let P := R.originalCCZReplayBlock B hJobs j
  let root := cczTreeRoot hDepth
  let actual := cczStateMembers (depth := D lam C) (j.val*cczDistillationNodes (D lam C)) s.verifierState
  let column := R.originalCCZForestPaddedColumns member clear pad j
  have hPrefix := R.originalCCZTreePrefix_complete j
  have hRest : R.originalCCZTreeRest R.nodes j = [] := by
    unfold originalCCZTreeRest
    rw [hPrefix,List.drop_length]
  unfold originalCCZForestTreeKet
  rw [hPrefix,hRest,P.originalArbitraryFrontier_root (member j) gates reports B.keyDigits hSlots column hDepth 1 1 x]
  simp only [Pi.one_apply,mul_one]
  have hPacket (i : Fin 3) : root.retainedPacket (member j) i = root.retainedPacket actual i := by
    unfold CCZTreeNode.retainedPacket
    rw [hMember]
  have hKey : (fun i => pad (.inl (j,root.retainedPacket (member j) i))) =
      (fun i => P.liveTreePad B.keyDigits s (root.retainedPacket actual i)) :=
    funext fun i => (hPad i).trans (congrArg (P.liveTreePad B.keyDigits s) (hPacket i))
  have hRead : (fun i => P.decoderPacketReport x (root.retainedPacket (member j) i)) =
      (P.originalNodeDecoderActiveRead root actual x).1 := by
    have he := P.originalNodeDecoderTerminalBasis_active root actual x
    refine Eq.trans ?_ he.symm
    funext i u
    rw [ambientPacketBasis_used,P.originalNodeDecoderActivePlace_at,hPacket]
    rfl
  change originalPaddedChildColumn R.π (fun i => pad (.inl (j,root.retainedPacket (member j) i)))
    (clear j (.inr root)) (fun i => P.decoderPacketReport x (root.retainedPacket (member j) i)) =
      authenticatedMagicColumn R.π (fun i => P.liveTreePad B.keyDigits s (root.retainedPacket actual i))
        (P.originalNodeDecoderActiveRead root actual x).1 * 1
  rw [hKey,hRead,hClear,mul_one,originalPaddedChildColumn_magic]

/-- At the last original forest boundary, the same live clean roots
and untouched target supplies form the exact target input. The
product of all retired physical amplitudes remains in the reference. -/
theorem originalCCZForestPureKet_eq_target
    (hPerm : B.perm = flatTrapPermutation R.π)
    (member : R.Roots → CCZPublicMembers (D lam C))
    (keys : R.Roots → MagicSource (D lam C) → RegisterKeys (V lam C) 3)
    (hFront : R.OriginalCCZForestFrontier B hJobs member keys R.nodes s)
    (fault : R.Roots → Fin (14^D lam C) → Bool) (clear : R.Clear)
    (hFault : ∀ j, (Finset.univ.filter (fun l => fault j l = true)).card < 2^D lam C)
    (hClear : R.OriginalCCZForestClearInvariant fault R.nodes clear)
    (pad : R.OriginalCCZForestSlot lam C → Pad (Positions (V lam C)))
    (hPadRoot : ∀ (j : R.Roots) i, pad (.inl (j,(cczTreeRoot hDepth).retainedPacket (member j) i)) =
      keys j (.inr (cczTreeRoot hDepth)) i)
    (initial : RegisterKeys (V lam C) (Width lam C))
    (retired : R.Roots → QState ambient) (blank : QState ambient) :
    let F := B.fourReplay gates reports hSlots
    let plans := preparationRosterPlans (V lam C) (D lam C) B.bits B.perm (Jobs lam C) B.tapes
    let bank := (targetOriginalFourPadBanksEquiv (V lam C) (D lam C) lam C F.originalRosterKeyTape.1).1
    let chart := B.selectedPhysicalInput R hJobs hDepth s
    let fresh := targetOriginalFreshPacketPlacement B R hJobs hRoster hDepth s
    let orderFull (u : Fin (Last lam C)) :=
      targetCCZSecretOrder (targetInstructionRosterBase lam C u.val) (FourRosterReplay.secrets B.tapes)
    (∀ t, pad (.inr t) = targetOriginalFreshPacketPadEquiv (V lam C) lam C bank t) →
    (∀ q : Fin (Width lam C), ∃ (L : PreparationLeafPlacement .zero (V lam C) B.base ambient B.sourceRounds plans),
      B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
      initial q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation (V lam C))
        (L.distillationBank B.keys) 0 (D lam C) ⟨0,by decide⟩) →
    ∀ (η : TargetInitialOutside chart → ℂ),
      (∀ x : Qubits ambient, (∏ j, retired j x) * blank x = η (fun w => x w.val)) →
      R.originalCCZForestPureKet B hJobs R.nodes member gates reports hSlots clear pad B.originalTargetCCZOrder fresh retired blank =
        targetOriginalLiveForestColumn B R hJobs hDepth s initial hSlots orderFull η := by
  intro F plans bank chart fresh orderFull hFresh hInitial η hOutside
  funext x
  let root := cczTreeRoot hDepth
  have hMember (j : R.Roots) : member j root =
      cczStateMembers (j.val*cczDistillationNodes (D lam C)) s.verifierState root :=
    (hFront.usedMembers j root (R.literalForestNodeEquiv (j,root)).isLt).symm
  have hLive (j : R.Roots) : Sum.inr root ∈ cczLiveSources (R.originalCCZTreePrefix R.nodes j) := by
    rw [R.originalCCZTreePrefix_complete j,cczLiveSources_root hDepth]
    exact Finset.mem_singleton_self _
  have hPad (j : R.Roots) (i : Fin 3) :
      pad (.inl (j,root.retainedPacket (member j) i)) =
        (R.originalCCZReplayBlock B hJobs j).liveTreePad B.keyDigits s (root.retainedPacket (member j) i) :=
    (hPadRoot j i).trans ((hFront.livePads j (.inr root) (hLive j) i).symm)
  have hTree (j : R.Roots) : R.originalCCZForestTreeKet B hJobs R.nodes member gates reports hSlots clear pad j x =
      targetOriginalLiveForestRootColumn B R hJobs hDepth s j x :=
    R.originalCCZForestPureTarget_root B hJobs hDepth s hSlots member clear pad j x (hMember j)
      (R.originalCCZForestClearInvariant_root fault clear hDepth hFault hClear j) (hPad j)
  have hOne (a : OriginalTargetFreshGroup lam C) :
      originalTargetFreshCipher R.π B.originalTargetCCZOrder a
        (fun i => pad (.inr (originalTargetFreshGroupEquiv lam C ⟨a,i⟩)))
        (fun i u => packetBit (x (fresh (originalTargetFreshGroupEquiv lam C ⟨a,i⟩,finProdFinEquiv u)))) =
      originalTargetFreshCipher R.π B.originalTargetCCZOrder a
        (fun i => targetOriginalFreshPacketPadEquiv (V lam C) lam C bank (originalTargetFreshGroupEquiv lam C ⟨a,i⟩))
        (fun i u => packetBit (x (fresh (originalTargetFreshGroupEquiv lam C ⟨a,i⟩,finProdFinEquiv u)))) := by
    exact congrArg (fun k => originalTargetFreshCipher R.π B.originalTargetCCZOrder a k _) (funext fun _ => hFresh _)
  have hFour := originalCCZForestStart_targetFresh_four B R hJobs hRoster hDepth s hSlots hPerm initial x hInitial
  let key := B.selectedPadInput R hJobs hDepth s initial
  have hPads : bank.targetInput (fun i => (key.ccz i).1) = key :=
    B.actualFourPadBanks_targetInput hSlots R hJobs hRoster.symm hDepth s initial hInitial
  have hCCZ (i : TargetCCZIndex lam C) :
      originalTargetFreshCipher R.π B.originalTargetCCZOrder (.inr i)
        (fun p => targetOriginalFreshPacketPadEquiv (V lam C) lam C bank
          (originalTargetFreshGroupEquiv lam C ⟨.inr i,p⟩))
        (fun p w => packetBit (x (fresh (originalTargetFreshGroupEquiv lam C ⟨.inr i,p⟩,finProdFinEquiv w)))) =
      targetOriginalLiveForestFreshColumn B R hJobs hDepth s initial orderFull i x := by
    have hAux : (fun p => padComponents (Positions (V lam C)) (bank.2 (i,p))) =
        padComponents (Positions (V lam C)) ∘ (key.ccz i).2 :=
      congrArg (fun k : TargetPhysicalPadInput (V lam C) lam C => padComponents (Positions (V lam C)) ∘ (k.ccz i).2) hPads
    change targetCCZFreshResource R.π (orderFull i.val) (fun p => padComponents (Positions (V lam C)) (bank.2 (i,p)))
      (chart.auxiliary i) x = targetCCZFreshResource R.π (orderFull i.val)
      (padComponents (Positions (V lam C)) ∘ (key.ccz i).2) (chart.auxiliary i) x
    rw [hAux]
  have hSupply : R.originalCCZForestFreshKet B.originalTargetCCZOrder fresh pad x =
      forestSelectedProduct F.originalWirePlacement
        (fun a => a ∈ Set.range (targetOriginalFourRoots (V lam C) (D lam C) lam C)) F.preparedLeaf x *
        ∏ i, targetOriginalLiveForestFreshColumn B R hJobs hDepth s initial orderFull i x := by
    unfold originalCCZForestFreshKet
    rw [Fintype.prod_sum_type,hFour]
    apply congrArg₂ (· * ·)
    · exact Finset.prod_congr rfl fun a _ => hOne (.inl a)
    · exact Finset.prod_congr rfl fun a _ => (hOne (.inr a)).trans (hCCZ a)
  unfold originalCCZForestPureKet targetOriginalLiveForestColumn
  rw [hSupply,← hOutside]
  simp only [hTree,Finset.prod_mul_distrib]
  let zeroH := forestSelectedProduct F.originalWirePlacement
    (fun a => a ∈ Set.range (targetOriginalFourRoots (V lam C) (D lam C) lam C)) F.preparedLeaf x
  let cczFresh := ∏ i, targetOriginalLiveForestFreshColumn B R hJobs hDepth s initial orderFull i x
  let roots := ∏ j, targetOriginalLiveForestRootColumn B R hJobs hDepth s j x
  let spent := ∏ j, retired j x
  change (roots * spent) * (zeroH * cczFresh * blank x) = zeroH * (roots * cczFresh) * (spent * blank x)
  ac_rfl

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
