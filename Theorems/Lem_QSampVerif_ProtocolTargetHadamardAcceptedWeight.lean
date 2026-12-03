import Theorems.Lem_QSampVerif_ProtocolTargetHadamardSpectators

set_option autoImplicit false
set_option maxHeartbeats 2250000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode TriorthogonalCCZ CCZInjection NativeEvalProgram
open scoped BigOperators Classical

/-- The complete padded output alphabet is a projective measurement
of the actual ordered read wires after the original native unitary. -/
theorem sharedEvalCoreStep_sum_bornWeight {ambient gates reports : ℕ}
    (E : EvalCircuit) (hWidth : E.N = ambient) (hGates : E.circ.flatten.length ≤ gates) (φ : QState ambient) :
    (∑ raw : Qubits reports, bornWeight (sharedEvalCoreStep φ
      (⟨E,hWidth.le,hGates,raw⟩ : SharedEvalRecord ambient gates reports))) = bornWeight φ := by
  subst ambient
  unfold bornWeight
  rw [Finset.sum_comm]
  trans ∑ y, ‖runLayered E.circ φ y‖ ^ 2
  · apply Finset.sum_congr rfl
    intro y _
    have hProject (r : Qubits reports) :
        ‖sharedEvalCoreStep φ (⟨E,le_rfl,hGates,r⟩ : SharedEvalRecord E.N gates reports) y‖ ^ 2 =
          if r = evalReport E reports y then ‖runLayered E.circ φ y‖ ^ 2 else 0 := by
      rw [sharedEvalCoreStep_fullWidth E hGates r φ y]
      by_cases he : r = evalReport E reports y
      · simp only [he,if_true]
      · simp only [if_neg he,if_neg (Ne.symm he),norm_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]
    simp only [hProject,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  · exact runLayered_preserves_born_weight E.circ φ

/-- The complete physical native H alphabet can be summed over canonical
strict Bell reports. Rejected trap sectors and nonzero padding have
zero physical amplitude on the authenticated initial state. -/
theorem targetHadamardAccepted_weight {Ref : Type*} {v depth ambient lam gates reports : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q)
    (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (next : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C (i.val+1)) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (memory : AmbientPacketReference ((targetHadamardLiveAddress i q hGate chart).trans global) → Ref)
    (hNext : ∀ j, next.place (q,j) = targetHadamardResourceAddress v depth lam C i q hGate (1,j))
    (hKeep : ∀ a ≠ q, ∀ j, next.place (a,j) = chart.place (a,j))
    (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v))
    (keys : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
    (ψ : Qubits (ambientWidth C.n (targetTicketBits lam C)) → Ref → ℂ) (hCount : 2*(3*7^v) ≤ reports) :
    let place := (targetHadamardLiveAddress i q hGate chart).trans global
    let E := nativeBellReadEval (pairs := 1) place
    ∀ hGates : E.circ.flatten.length ≤ gates,
      let input (x : Qubits ambient) := encodeRegister v _ π keys ψ
        (ambientPacketBasis (chart.place.trans global) x).1 (memory (ambientPacketBasis place x).2) *
        encryptedHadamardResource v π first second ((ambientPacketBasis place x).1 1)
          ((targetHadamardSpectators i q hGate chart global memory (ambientPacketBasis place x).2).1)
      let record (reply : Qubits reports) : SharedEvalRecord ambient gates reports := ⟨E,le_rfl,hGates,reply⟩
      (∑ raw : BellRecord v, if (decodeBell v π (keys q) first raw).isSome then
        bornWeight (sharedEvalCoreStep input (record (targetHadamardPaddedReply hCount raw))) else 0) = bornWeight input := by
  intro place E hGates input record
  let padding := targetHadamardPaddedReply hCount
  let mass (r : Qubits reports) := bornWeight (sharedEvalCoreStep input (record r))
  have hOutside (r : Qubits reports) (hr : r ∉ Set.range padding) : mass r = 0 := by
    change bornWeight (sharedEvalCoreStep input (record r)) = 0
    rw [show sharedEvalCoreStep input (record r) = 0 from targetHadamardPaddedReply_outside hCount place r hr input hGates]
    simp [bornWeight]
  have hReject (raw : BellRecord v) (h : decodeBell v π (keys q) first raw = none) : mass (padding raw) = 0 := by
    have hz : sharedEvalCoreStep input (record (padding raw)) = 0 := by
      funext x
      have hStep := targetHadamardSharedBranch i q hGate chart next global memory hNext hKeep π first second keys ψ
        (padding raw) hCount x hGates
      dsimp only at hStep
      rw [show nativeBellRawPair (pairs := 1) (fun j => (List.ofFn (padding raw)).getD j.val false) 0 = raw from
        targetHadamardPaddedReply_prefix hCount raw,h] at hStep
      rw [show sharedEvalCoreStep input (record (padding raw)) x = _ from hStep]
      exact ite_self _
    change bornWeight (sharedEvalCoreStep input (record (padding raw))) = _
    rw [hz]
    simp [bornWeight]
  calc
    _ = ∑ raw : BellRecord v, mass (padding raw) := by
      apply Finset.sum_congr rfl
      intro raw _
      cases h : decodeBell v π (keys q) first raw with
      | none => simp only [Option.isSome_none,Bool.false_eq_true,if_false,hReject raw h]
      | some b => simp only [Option.isSome_some,if_true]; rfl
    _ = ∑ r ∈ Finset.univ.map padding, mass r := (Finset.sum_map Finset.univ padding mass).symm
    _ = ∑ r : Qubits reports, mass r := by
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro r _ hr
      exact hOutside r (fun ⟨raw,he⟩ => hr (Finset.mem_map.mpr ⟨raw,Finset.mem_univ _,he⟩))
    _ = _ := sharedEvalCoreStep_sum_bornWeight E rfl hGates input

/-- Read the accepted H sector directly as a subset of the actual padded
transcript alphabet, which indexes the shared adaptive prover. -/
theorem targetHadamardAccepted_sum_padded {A : Type*} [AddCommMonoid A] {v reports : ℕ}
    (hCount : 2*(3*7^v) ≤ reports) (π : Equiv.Perm (Positions v)) (key first : Pad (Positions v))
    (value : Qubits reports → A) :
    let pad := targetHadamardPaddedReply hCount
    (∑ raw : BellRecord v, if (decodeBell v π key first raw).isSome then value (pad raw) else 0) =
      ∑ reply : Qubits reports, if ∃ raw : BellRecord v, pad raw = reply ∧ (decodeBell v π key first raw).isSome then
        value reply else 0 := by
  intro pad
  let mass (reply : Qubits reports) := if ∃ raw : BellRecord v, pad raw = reply ∧ (decodeBell v π key first raw).isSome then value reply else 0
  have hSelect (r : BellRecord v) : (∃ raw : BellRecord v, pad raw = pad r ∧ (decodeBell v π key first raw).isSome) ↔
      (decodeBell v π key first r).isSome := by
    constructor
    · rintro ⟨raw,hEq,hSome⟩
      exact (pad.injective hEq) ▸ hSome
    · exact fun h => ⟨r,rfl,h⟩
  calc
    _ = ∑ r : BellRecord v, mass (pad r) := by simp only [mass,hSelect]
    _ = ∑ r ∈ Finset.univ.map pad, mass r := (Finset.sum_map Finset.univ pad mass).symm
    _ = ∑ r : Qubits reports, mass r := by
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro reply _ hOut
      exact if_neg (fun ⟨raw,hEq,_⟩ => hOut (Finset.mem_map.mpr ⟨raw,Finset.mem_univ _,hEq⟩))

end QSampVerif
