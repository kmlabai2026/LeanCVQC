import Theorems.Lem_QSampVerif_ProtocolTargetCCZBoundaryState
import Theorems.Lem_QSampVerif_ProtocolTargetChartTransport

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9400

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode TriorthogonalCCZ
open CCZInjection Distillation

/-- A rooted accepted CCZ bank uses either original live input wires or
its own original fresh jobs. Its entire active bank lies before the next
logical resource boundary in the common global original layout. -/
theorem targetCCZBoundaryGeometry {v depth ambient lam : ℕ} {C : TargetCircuit}
    {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (hDepth : 0 < depth)
    (B : TargetAcceptedLayout v depth ambient lam C)
    (hProtocolDepth : depth = Nat.clog 2 ((protocolScale lam C.encode.length)^3+2*(8*protocolScale lam C.encode.length)+1))
    (hJobs : cczGlobalJobs depth before after = protocolPreparationJobs lam C) (hRoster : P.roster = B.roster)
    (i : Fin (compiledTargetWord lam C).length)
    (operand : Fin 3 ↪ Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .ccz (operand 0) (operand 1) (operand 2))
    (hStart : before.length = targetInstructionRosterBase lam C i.val)
    (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (rooted : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      before.length (cczGlobalJobs depth before after))
    (member : CCZPublicMembers depth) (order : Fin 3 → Bool)
    {R : TargetCCZAuxiliaryBank v before.length depth P.roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) :
    let global := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
      (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit
    let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
    let current := chart.place.trans B.place
    let curr := targetFutureWires B.place (targetInstructionRosterBase lam C i.val)
    let later := targetFutureWires B.place (targetInstructionRosterBase lam C (i.val+1))
    rooted.place.trans global = current →
    (∀ r j, G.place (.inl (E (.inl r)),j) = global
        (cczTreePreparedAddress v depth before after ((cczTreeRoot hDepth).retainedPacket member r,j))) →
    (∀ r j, G.place (.inl (E (.inr r)),j) = global (rooted.place (operand r,j))) →
    (∀ p j, G.place (.inr p,j) = P.targetUseFreshPlacement (p,j)) →
    (∀ p, G.place p ∈ Set.range current ∨ G.place p ∈ curr) ∧
    (∀ p, G.place p ∉ later) ∧
    ∀ (u : OutsideSelection operand) j,
      current (u.val,j) ∉ Set.range (orderedNativeUsePlace order (targetCCZLocalBankPlace G.place)) := by
  intro global E current curr later hRooted hMagic hData hFresh
  have hAt (p : PreparedRosterAddress v depth (cczGlobalJobs depth before after)) :
      global p = B.place (transportPreparedRosterAddress hJobs p) :=
    preparationRosterWire_transport v depth ambient hJobs P.bits P.base P.sourceRounds B.bits B.base B.sourceRounds
      P.π B.perm P.tapes P.keys B.tapes B.keys P.tapes_length B.tapesLength P.dataFits B.dataFits P.keysFit B.keysFit hRoster p
  have hCut : targetInstructionRosterBase lam C (i.val+1) =
      before.length+(gatePreparationJobs (cczDistillationNodes depth) true).length := by
    rw [targetInstructionRosterBase_succ,hGate,PhysicalEmitter.gateTag,hStart,hProtocolDepth]
  refine ⟨?_,?_,?_⟩
  · rintro ⟨p,j⟩
    rcases p with p | p
    · obtain ⟨r,rfl⟩ := E.surjective p
      rcases r with r | r
      · apply Or.inr
        let a := cczTreePreparedAddress v depth before after ((cczTreeRoot hDepth).retainedPacket member r,j)
        refine ⟨transportPreparedRosterAddress hJobs a,?_,(hAt a).symm.trans (hMagic r j).symm⟩
        rw [transportPreparedRosterAddress_job,← hStart]
        exact (Nat.le_add_right ..).trans (targetCCZRootJob_after (before := before) (after := after) hDepth member r j)
      · apply Or.inl
        exact ⟨(operand r,j),(congrArg (fun p : _ ↪ Fin ambient => p (operand r,j)) hRooted).symm.trans (hData r j).symm⟩
    · apply Or.inr
      let a := targetCCZFreshPreparedAddress v depth before after p j
      refine ⟨transportPreparedRosterAddress hJobs a,?_,(hAt a).symm.trans (hFresh p j).symm⟩
      rw [transportPreparedRosterAddress_job,← hStart]
      exact Nat.le_add_right ..
  · intro p
    obtain ⟨a,ha,he⟩ := targetCCZBank_beforeNext P hDepth member rooted operand G hMagic hData hFresh p
    rw [← he,hAt a]
    apply targetOlderWire_not_future
    rwa [transportPreparedRosterAddress_job,hCut]
  · intro u j
    rw [targetCCZOrderedBank_range,← hRooted]
    exact targetCCZBank_away_fromLive P hDepth member rooted operand G hMagic hData hFresh u.val u.2 j

end QSampVerif
