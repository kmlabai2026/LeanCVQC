import Theorems.Lem_QSampVerif_ProtocolTargetHadamardWeight
import Theorems.Lem_QSampVerif_CCZNativeClearSteps

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7600

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode TriorthogonalCCZ CCZInjection NativeEvalProgram

/-- Reference bits of the already prepared resource bank and earlier
history which are outside both the live inputs and the current H pair. -/
abbrev TargetHadamardOutside {v depth ambient lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q)
    (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient) :=
  {w : Fin ambient // w ∉ Set.range (chart.place.trans global) ∧
    w ∉ Set.range ((targetHadamardResourceAddress v depth lam C i q hGate).trans global)}

/-- The strict physical H branch moves its measured Bell coordinates
out of the live state. The initialized resource and old live ciphertext
become the updated encoded register and a separate complement state. -/
theorem targetHadamardSharedProduct {v depth ambient lam gates reports : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q)
    (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (next : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C (i.val+1)) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (hNext : ∀ j, next.place (q,j) = targetHadamardResourceAddress v depth lam C i q hGate (1,j))
    (hKeep : ∀ a ≠ q, ∀ j, next.place (a,j) = chart.place (a,j))
    (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v))
    (keys : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
    (ψ : QState (ambientWidth C.n (targetTicketBits lam C)))
    (ξ : (TargetHadamardOutside i q hGate chart global → Bool) → ℂ) (φ : QState ambient)
    (raw : BellRecord v) (label : BellLabel) (hDecode : decodeBell v π (keys q) first raw = some label)
    (hCount : 2*(3*7^v) ≤ reports) :
    let resource := (targetHadamardResourceAddress v depth lam C i q hGate).trans global
    let place := (targetHadamardLiveAddress i q hGate chart).trans global
    let E := nativeBellReadEval (pairs := 1) place
    ∀ hGates : E.circ.flatten.length ≤ gates,
    (∀ x : Qubits ambient, φ x =
      encodeRegister v _ π keys (fun b (_ : Unit) => ψ b) (ambientPacketBasis (chart.place.trans global) x).1 () *
        encryptedHadamardResource v π first second ((ambientPacketBasis resource x).1 0) ((ambientPacketBasis resource x).1 1) *
        ξ (fun w => x w.val)) →
    let reply := targetHadamardPaddedReply hCount raw
    let record : SharedEvalRecord ambient gates reports := ⟨E,le_rfl,hGates,reply⟩
    let outKeys := Function.update keys q (absorbLogicalFrame π second label.1 label.2)
    ∃ rest : AmbientPacketReference (next.place.trans global) → ℂ,
      sharedEvalCoreStep φ record = ambientPacketState (next.place.trans global) (fun a r =>
        encodeRegister v _ π outKeys (logicalHadamardAt q (fun b (_ : Unit) => ψ b)) a () * rest r) := by
  classical
  intro resource place E hGates hφ reply record outKeys
  let measured (r : Fin 2) (j : Fin (3*7^v)) := place (r,j)
  let after := next.place.trans global
  have hMemory (w : TargetHadamardOutside i q hGate chart global) : w.val ∉ Set.range place := by
    rintro ⟨⟨a,j⟩,he⟩
    fin_cases a
    · exact w.2.1 ⟨(q,j),he⟩
    · exact w.2.2 ⟨(0,j),he⟩
  have hMemoryAfter (w : TargetHadamardOutside i q hGate chart global) : w.val ∉ Set.range after := by
    rintro ⟨⟨a,j⟩,he⟩
    change global (next.place (a,j)) = _ at he
    by_cases ha : a = q
    · subst a
      rw [hNext] at he
      exact w.2.2 ⟨(1,j),he⟩
    · rw [hKeep a ha] at he
      exact w.2.1 ⟨(a,j),he⟩
  have hMeasuredAfter (a : Fin 2) (j : Fin (3*7^v)) : measured a j ∉ Set.range after := by
    rintro ⟨⟨b,k⟩,he⟩
    change global (next.place (b,k)) = measured a j at he
    by_cases hb : b = q
    · subst b
      rw [hNext] at he
      exact (targetHadamardSpectatorWires i q hGate chart global).1 k ⟨(a,j),he.symm⟩
    · rw [hKeep b hb] at he
      exact (targetHadamardSpectatorWires i q hGate chart global).2 ⟨b,hb⟩ k ⟨(a,j),he.symm⟩
  let memory (r : AmbientPacketReference place) := fun w : TargetHadamardOutside i q hGate chart global =>
    r ⟨w.val,hMemory w⟩
  let input := fun b r => ξ r * ψ b
  let coeff := authenticatedHadamardCoeff v π (keys q) first second raw label
  let check (r : AmbientPacketReference after) : BellRecord v :=
    (fun p => packetBit (r ⟨measured 0 (finProdFinEquiv p),hMeasuredAfter 0 _⟩),
      fun p => packetBit (r ⟨measured 1 (finProdFinEquiv p),hMeasuredAfter 1 _⟩))
  let rest (r : AmbientPacketReference after) :=
    if check r = raw then coeff * ξ (fun w => r ⟨w.val,hMemoryAfter w⟩) else 0
  refine ⟨rest,?_⟩
  have hNative (x : Qubits ambient) := targetHadamardSharedBranch i q hGate chart next global memory hNext hKeep
    π first second keys input reply hCount x hGates
  let f (x : Qubits ambient) :=
    encodeRegister v _ π keys input (ambientPacketBasis (chart.place.trans global) x).1 (memory (ambientPacketBasis place x).2) *
      encryptedHadamardResource v π first second ((ambientPacketBasis place x).1 1)
        ((targetHadamardSpectators i q hGate chart global memory (ambientPacketBasis place x).2).1)
  have hf : φ = f := by
    funext x
    rw [hφ]
    have hFirst : (ambientPacketBasis resource x).1 0 = (ambientPacketBasis place x).1 1 := by
      funext j
      rw [ambientPacketBasis_used,ambientPacketBasis_used]
      rfl
    have hSecond : (ambientPacketBasis resource x).1 1 =
        (targetHadamardSpectators i q hGate chart global memory (ambientPacketBasis place x).2).1 := by
      funext j
      rw [ambientPacketBasis_used]
      rfl
    change _ = encodeRegister v _ π keys input (ambientPacketBasis (chart.place.trans global) x).1 (memory (ambientPacketBasis place x).2) * _
    rw [hFirst,hSecond,show input = (fun b r => ξ r * (fun b (_ : Unit) => ψ b) b ()) from rfl,
      encodeRegister_mulRef _ _ _ _ (fun b (_ : Unit) => ψ b) (fun _ => ()) ξ]
    dsimp only [memory,ambientPacketBasis_unused]
    ring
  funext x
  rw [hf]
  have hx := hNative x
  change sharedEvalCoreStep f record x = _ at hx
  rw [hx,targetHadamardPaddedReply_prefix hCount raw,hDecode,targetHadamardPaddedReply_native hCount place]
  have hCheck : check (ambientPacketBasis after x).2 = ((ambientPacketBasis place x).1 0,(ambientPacketBasis place x).1 1) := by
    dsimp only [check,measured,ambientPacketBasis_unused]
    rfl
  have hGuard : (targetHadamardPaddedReply hCount ((ambientPacketBasis place x).1 0,(ambientPacketBasis place x).1 1) = reply)
      ↔ check (ambientPacketBasis after x).2 = raw := by
    rw [hCheck]
    exact (targetHadamardPaddedReply hCount).injective.eq_iff
  dsimp only [ambientPacketState]
  by_cases h : check (ambientPacketBasis after x).2 = raw
  · have h' : check (ambientPacketBasis (next.place.trans global) x).2 = raw := h
    simp only [if_pos (hGuard.mpr h),rest,if_pos h']
    have hLinear := encodeRegister_mulRef _ _ π outKeys (logicalHadamardAt q (fun b (_ : Unit) => ψ b))
      (fun _ => ()) ξ (ambientPacketBasis after x).1 (memory (ambientPacketBasis place x).2)
    have hLogical (b : Qubits (ambientWidth C.n (targetTicketBits lam C))) (r : TargetHadamardOutside i q hGate chart global → Bool) :
        logicalHadamardAt q input b r = ξ r * logicalHadamardAt q (fun b (_ : Unit) => ψ b) b () := by
      unfold logicalHadamardAt input
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [show logicalHadamardAt q input = fun b r => ξ r * logicalHadamardAt q (fun b (_ : Unit) => ψ b) b ()
      from funext fun b => funext (hLogical b),hLinear]
    dsimp only [after,memory,ambientPacketBasis_unused,coeff,outKeys]
    ring
  · have h' : check (ambientPacketBasis (next.place.trans global) x).2 ≠ raw := h
    simp only [if_neg (fun he => h (hGuard.mp he)),rest,if_neg h',mul_zero]

end QSampVerif
