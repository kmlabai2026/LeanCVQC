import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestTerminalGeometry
import Theorems.Lem_QSampVerif_ProtocolTargetPhysicalInitialSurjective
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalFrontierReference

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 11100
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation CCZInjection NativeFixedTranscript
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C

variable {ambient lam : ℕ} {C : TargetCircuit}
variable (R : NativeCCZRun (V lam C) (D lam C) ambient) (B : TargetAcceptedLayout (V lam C) (D lam C) ambient lam C)
variable (hJobs : R.jobs = Jobs lam C) (hRoster : B.roster = R.roster) (hDepth : 0 < D lam C) (s : NativeCCZKeyState (V lam C))
variable (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers (D lam C))

include hRoster in
/-- The original target selects each completed physical root and each unopened target packet exactly once. -/
theorem targetOriginalCCZForestTerminal_surjective :
    let node := cczTreeRoot hDepth
    (∀ j, member j node = cczStateMembers (j.val*cczDistillationNodes (D lam C)) s.verifierState node) →
    Function.Surjective (targetPhysicalInitialRead (B.selectedPhysicalInput R hJobs hDepth s)) := by
  intro root hMember
  let e := targetOriginalCCZRootEquiv R hJobs
  let geom := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
  let input := B.selectedPhysicalInput R hJobs hDepth s
  let place (a : TargetOriginalFreshPacket lam C ⊕ (TargetCCZIndex lam C × Fin 3)) : R.OriginalCCZForestSlot lam C :=
    match a with
    | .inl p => .inr p
    | .inr (i,r) => .inl (e i,root.retainedPacket (member (e i)) r)
  have hSlot : Function.Injective place := by
    rintro (a | ⟨i,r⟩) (b | ⟨j,q⟩) he
    · exact congrArg Sum.inl (Sum.inr.inj he)
    · cases he
    · cases he
    · have hs : (e i,root.retainedPacket (member (e i)) r) = (e j,root.retainedPacket (member (e j)) q) := Sum.inl.inj he
      have hi := e.injective (congrArg Prod.fst hs)
      subst j
      have hr := (cczRetainedPacket root (member (e i))).injective (congrArg Prod.snd hs)
      subst q
      rfl
  have hMap (a : (TargetOriginalFreshPacket lam C ⊕ (TargetCCZIndex lam C × Fin 3)) × Fin (3*7^V lam C)) :
      geom (place a.1,a.2) = input.initialPacketWire a := by
    rcases a with ⟨p | ⟨i,r⟩,u⟩
    · rfl
    · exact R.targetOriginalCCZForestTerminal_rootWire B hJobs hRoster hDepth s member i r u (hMember (e i))
  apply targetPhysicalInitialRead_surjective_of_packetWire
  intro a b h
  have he := geom.injective ((hMap a).trans (h.trans (hMap b).symm))
  have hBit := congrArg Prod.snd he
  exact Prod.ext (hSlot (congrArg Prod.fst he)) hBit

/-- The last complete forest reference becomes the original normalized target reference with the same ambient operator and outside amplitude. -/
theorem targetOriginalCCZForestTerminal_mass {n : ℕ}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hMember : ∀ j,
      member j (cczTreeRoot hDepth) = cczStateMembers (j.val*cczDistillationNodes (D lam C)) s.verifierState (cczTreeRoot hDepth))
    (K : Matrix (Qubits n) (Qubits ambient) ℂ) :
    let chart := B.selectedPhysicalInput R hJobs hDepth s
    let geom := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
    let final := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C R.nodes member)
    let hRange := R.targetOriginalCCZForestTerminal_range B hJobs hRoster hDepth s member hMember
    ∀ ξ : AmbientPacketReference final → ℂ,
      let η := targetPlacedFrontierOutside chart final hRange ξ
      let Ω := nativePacketUniformReference (targetChronologicalBasis (V lam C) lam C Unit hOut split tracks 0)
      let E := targetOriginalInitialPlacement chart hOut split tracks η
      let A := ambientPacketBasis final
      refMass Ω (K * E) = refMass ((liveReference _ (amplitudeDensity ξ)).submatrix A A) K := by
  intro chart geom final hRange ξ
  exact targetOriginalInitialPlacement_frontierMass chart final hRange
    (R.targetOriginalCCZForestTerminal_surjective B hJobs hRoster hDepth s member hMember) hOut split tracks ξ K

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
