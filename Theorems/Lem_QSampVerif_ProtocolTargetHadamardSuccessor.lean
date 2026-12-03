import Theorems.Lem_QSampVerif_ProtocolTargetHadamardGeometry
import Theorems.Lem_QSampVerif_TriorthogonalNativePhysicalCNOT

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms HonestSourceEval RealCompilerLayout TrapCode TriorthogonalCCZ

/-- The H successor chart depends only on the original resource geometry.
The decoded frame changes only the selected logical key. -/
theorem targetHadamardLiveSuccessor {v depth ambient lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q)
    (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient) :
    let resource := targetHadamardResourceAddress v depth lam C i q hGate
    ∃ next : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C (i.val+1)) (protocolPreparationJobs lam C),
      (∀ j, next.place (q,j) = resource (1,j)) ∧ (∀ r ≠ q, ∀ j, next.place (r,j) = chart.place (r,j)) ∧
      ∀ old (key : Pad (Positions v)),
        (chart.rows global old).set q.val (targetLivePacket (fun j => global (resource (1,j))) key) =
          next.rows global (Function.update old q key) := by
  intro resource
  let operand : Fin 1 ↪ Fin (ambientWidth C.n (targetTicketBits lam C)) := ⟨fun _ => q,fun a b _ => Subsingleton.elim a b⟩
  let second : Fin 1 ↪ Fin 2 := ⟨fun _ => 1,fun a b _ => Subsingleton.elim a b⟩
  let fresh := (second.prodMap (Function.Embedding.refl _)).trans resource
  have hCut : targetInstructionRosterBase lam C i.val < targetInstructionRosterBase lam C (i.val+1) := by
    rw [targetInstructionRosterBase_succ,hGate,PhysicalEmitter.gateTag]
    simp [gatePreparationJobs]
  have hFresh (p : Fin 1 × Fin (3*7^v)) : targetInstructionRosterBase lam C i.val ≤ (fresh p).1.val ∧
      (fresh p).1.val < targetInstructionRosterBase lam C (i.val+1) := by
    change targetInstructionRosterBase lam C i.val ≤ (resource (1,p.2)).1.val ∧
      (resource (1,p.2)).1.val < targetInstructionRosterBase lam C (i.val+1)
    rw [targetHadamardResourceAddress_job]
    exact ⟨le_rfl,hCut⟩
  let next := chart.replace operand fresh hCut.le hFresh
  refine ⟨next,fun j => chart.replace_written operand fresh hCut.le hFresh 0 j,?_ ,?_⟩
  · intro r hr j
    exact chart.replace_kept operand fresh hCut.le hFresh r j (fun _ => Ne.symm hr)
  · intro old key
    have he : LivePreparedRoster.replaceKeys operand old (fun _ => key) = Function.update old q key := by
      funext r
      by_cases h : r = q
      · subst r
        rw [Function.update_self]
        exact LivePreparedRoster.replaceKeys_written operand old (fun _ => key) 0
      · rw [Function.update_of_ne h]
        exact LivePreparedRoster.replaceKeys_kept operand old (fun _ => key) r (fun _ => Ne.symm h)
    exact (chart.rows_replace_hadamard global operand fresh hCut.le hFresh old key).trans (congrArg (next.rows global) he)

/-- Both the unchanged live packets and the second H endpoint belong to
unmeasured physical coordinates of the literal H Bell read. -/
theorem targetHadamardSpectatorWires {v depth ambient lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q)
    (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient) :
    let resource := targetHadamardResourceAddress v depth lam C i q hGate
    let place := (targetHadamardLiveAddress i q hGate chart).trans global
    (∀ j, global (resource (1,j)) ∉ Set.range place) ∧
    (∀ (r : Off q) j, global (chart.place (r.1,j)) ∉ Set.range place) := by
  intro resource place
  have hJob (a : Fin 2) (j : Fin (3*7^v)) := targetHadamardResourceAddress_job v depth lam C i q hGate a j
  have hDisjoint (r : Fin (ambientWidth C.n (targetTicketBits lam C))) (j k : Fin (3*7^v)) (s : Fin 2) :
      global (chart.place (r,j)) ≠ global (resource (s,k)) := by
    intro h
    have hAt := congrArg (fun p : PreparedRosterAddress v depth (protocolPreparationJobs lam C) => p.1.val) (global.injective h)
    rw [hJob] at hAt
    exact (Nat.ne_of_lt (chart.earlier r j)) hAt
  constructor
  · intro j h
    obtain ⟨⟨s,k⟩,hs⟩ := h
    fin_cases s
    · exact hDisjoint q k j 1 hs
    · have he : (0 : Fin 2) = 1 := congrArg Prod.fst (resource.injective (global.injective hs))
      exact (by decide : (0 : Fin 2) ≠ 1) he
  · intro r j h
    obtain ⟨⟨s,k⟩,hs⟩ := h
    fin_cases s
    · exact r.2 (congrArg Prod.fst (chart.place.injective (global.injective hs))).symm
    · exact hDisjoint r.1 j k 0 hs.symm

end QSampVerif
