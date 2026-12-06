import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureTarget
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestTerminalOutside
import Theorems.Lem_QSampVerif_ProtocolTargetStrictRefinement

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 12800
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open HNTest.NativeMeasurement RealCompilerLayout NativeFixedTranscript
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
    (hJobs : R.jobs = Jobs lam C) (hRoster : B.roster = R.roster)
    (hDepth : 0 < D lam C) (s : NativeCCZKeyState (V lam C))
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ gates ∧ 3*k.resourceRows (V lam C) ≤ reports)

private abbrev Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev Clear := R.Roots → MagicSource (D lam C) → RegisterBasis (V lam C) 3 → ℂ

/-- The fully executed original clean forest supplies the chronological
target's padded column and exact normalized reference under the same
arbitrary rectangular ciphertext operator. -/
theorem originalCCZForestPureKet_targetRow {n : ℕ}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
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
    (retired : R.Roots → QState ambient) (blank : QState ambient)
    (hRetired : ∀ j, (R.originalCCZReplayBlock B hJobs j).TreeResidueSupported (member j)
      (R.originalCCZTreePrefix R.nodes j) (retired j))
    (record : TargetStrictDecodedTape lam C) (K : Matrix (Qubits n) (Qubits ambient) ℂ) :
    let F := B.fourReplay gates reports hSlots
    let plans := preparationRosterPlans (V lam C) (D lam C) B.bits B.perm (Jobs lam C) B.tapes
    let bank := (targetOriginalFourPadBanksEquiv (V lam C) (D lam C) lam C F.originalRosterKeyTape.1).1
    let chart := B.selectedPhysicalInput R hJobs hDepth s
    let fresh := targetOriginalFreshPacketPlacement B R hJobs hRoster hDepth s
    let geom := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
    let final := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C R.nodes member)
    (∀ t, pad (.inr t) = targetOriginalFreshPacketPadEquiv (V lam C) lam C bank t) →
    (∀ q : Fin (Width lam C), ∃ (L : PreparationLeafPlacement .zero (V lam C) B.base ambient B.sourceRounds plans),
      B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
      initial q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation (V lam C))
        (L.distillationBank B.keys) 0 (D lam C) ⟨0,by decide⟩) →
    SupportedAwayFrom (Set.range final) blank →
    ∀ (hMem : ∀ j, member j (cczTreeRoot hDepth) =
        cczStateMembers (j.val*cczDistillationNodes (D lam C)) s.verifierState (cczTreeRoot hDepth)),
      let hRange := R.targetOriginalCCZForestTerminal_range B hJobs hRoster hDepth s member hMem
      let ξ := R.originalCCZForestExterior final retired blank
      let η := targetPlacedFrontierOutside chart final hRange ξ
      let b := record.padRefinement (fun p => B.originalTargetCCZOrder p.1 p.2)
      let key := B.selectedPadInput R hJobs hDepth s initial
      let G := K * targetOriginalInitialPlacement chart hOut split tracks η
      let φ := R.originalCCZForestPureKet B hJobs R.nodes member gates reports hSlots clear pad
        B.originalTargetCCZOrder fresh retired blank
      let Ω := nativePacketUniformReference (targetChronologicalBasis (V lam C) lam C Unit hOut split tracks 0)
      let A := ambientPacketBasis final
      amplitudeDensity (K *ᵥ φ) =
        amplitudeDensity (G *ᵥ key.initialCipherColumn hOut R.π split tracks b 1 (fun _ : Unit => 1)) ∧
      refMass Ω G = refMass ((liveReference _ (amplitudeDensity ξ)).submatrix A A) K := by
  intro F plans bank chart fresh geom final hFresh hInitial hBlank hMem hRange ξ η b key G φ Ω A
  have hOutside := R.originalCCZForestExterior_target_at B hJobs hRoster hDepth s member retired blank hRetired hMem hBlank
  let orderFull (u : Fin (Last lam C)) :=
    targetCCZSecretOrder (targetInstructionRosterBase lam C u.val) (FourRosterReplay.secrets B.tapes)
  have hPure : φ = targetOriginalLiveForestColumn B R hJobs hDepth s initial hSlots orderFull η :=
    R.originalCCZForestPureKet_eq_target B hJobs hRoster hDepth s hSlots hPerm member keys hFront fault clear
      hFault hClear pad hPadRoot initial retired blank hFresh hInitial η hOutside
  have hOrder (i : TargetCCZIndex lam C) : orderFull i.val = b.order i.val := by
    funext g
    exact (TargetStrictDecodedTape.padRefinement_order record (fun p => B.originalTargetCCZOrder p.1 p.2) i g).symm
  have hPhysical : targetOriginalLiveForestColumn B R hJobs hDepth s initial hSlots orderFull η =
      targetOriginalLiveForestColumn B R hJobs hDepth s initial hSlots b.order η := by
    funext x
    unfold targetOriginalLiveForestColumn targetOriginalLiveForestFreshColumn
    simp only [hOrder]
  have hPlacement := (targetOriginalLiveForestColumn_placed B R hJobs hDepth s initial hOut split tracks b
    hPerm hRoster hSlots η hInitial).2 n K
  refine ⟨?_,R.targetOriginalCCZForestTerminal_mass B hJobs hRoster hDepth s member hOut split tracks hMem K ξ⟩
  have hKet := (congrArg (fun a : QState ambient => K *ᵥ a) (hPure.trans hPhysical)).trans hPlacement
  exact congrArg (fun a : QState n => amplitudeDensity a) hKet

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
