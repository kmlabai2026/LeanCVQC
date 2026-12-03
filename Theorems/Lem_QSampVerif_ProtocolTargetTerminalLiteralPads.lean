import Theorems.Lem_QSampVerif_ProtocolTargetTerminalDensity
import Theorems.Lem_QSampVerif_ProtocolTargetTerminalConsumedPads

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ RealCompilerLayout NativeEvalProgram
open scoped Matrix Kronecker Classical

/-- Chronological order in the physical chart containing only the
designated terminal output packets. -/
def targetTerminalPacketOrder (n : ℕ) : List (Fin n) := List.ofFn id

/-- The actual padded terminal bytes of a prescribed physical report,
in the verifier's chronological output-packet order. -/
noncomputable def literalTerminalPaddedReport {v n ambient reports : ℕ}
    (place : Fin n × Fin (3*7^v) ↪ Fin ambient) (a : RegisterBasis v n) :
    Fin (targetTerminalPacketOrder n).length → Qubits reports :=
  fun i => evalReport (nativePacketReadEval .z (targetTerminalPacketPlace place ((targetTerminalPacketOrder n)[i])))
    reports ((ambientPacketBasis place).symm (a,fun _ => false))

private theorem targetTerminalPacketOrder_get {n : ℕ} (i : Fin (targetTerminalPacketOrder n).length) :
    (targetTerminalPacketOrder n)[i] = ⟨i.val,by simpa only [targetTerminalPacketOrder,List.length_ofFn] using i.isLt⟩ := by
  exact List.getElem_ofFn _

theorem literalTerminalPaddedReport_packet {v n ambient reports : ℕ}
    (place : Fin n × Fin (3*7^v) ↪ Fin ambient) (a : RegisterBasis v n) (hWidth : 3*7^v ≤ reports)
    (i : Fin (targetTerminalPacketOrder n).length) :
    nativeRawPacket (reports := 1)
      (fun j => (List.ofFn (literalTerminalPaddedReport (reports := reports) place a i)).getD j.val false) 0 =
      a ((targetTerminalPacketOrder n)[i]) := by
  let q := (targetTerminalPacketOrder n)[i]
  let y := (ambientPacketBasis place).symm (a,fun _ => false)
  have h := targetNativeTerminalReport (targetTerminalPacketPlace place q) hWidth y
  change _ = (ambientPacketBasis (targetTerminalPacketPlace place q) y).1 0 at h
  change nativeRawPacket (reports := 1) (fun j => (List.ofFn (evalReport (nativePacketReadEval .z (targetTerminalPacketPlace place q)) reports y)).getD j.val false) 0 = a q
  rw [h]
  funext p
  have eq : (ambientPacketBasis place y).1 q p = a q p := by
    rw [show ambientPacketBasis place y = (a,fun _ => false) from Equiv.apply_symm_apply _ _]
  rw [← eq,ambientPacketBasis_used,ambientPacketBasis_used]
  rfl

theorem literalTerminalPaddedReport_injective {v n ambient reports : ℕ}
    (place : Fin n × Fin (3*7^v) ↪ Fin ambient) (hWidth : 3*7^v ≤ reports) :
    Function.Injective (literalTerminalPaddedReport (reports := reports) place) := by
  intro a b h
  funext j
  let i : Fin (targetTerminalPacketOrder n).length := ⟨j.val,by simpa only [targetTerminalPacketOrder,List.length_ofFn] using j.isLt⟩
  have eq : (targetTerminalPacketOrder n)[i] = j := (targetTerminalPacketOrder_get i).trans (Fin.ext rfl)
  have hi := congrFun h i
  have hA := literalTerminalPaddedReport_packet place a hWidth i
  have hB := literalTerminalPaddedReport_packet place b hWidth i
  rw [hi,eq] at hA
  rw [eq] at hB
  exact hA.symm.trans hB

/-- Exact literal output on the complete terminal record. The returned
word is the chronological logical packet string. -/
theorem literalTerminalPaddedReport_decoder {v n ambient reports : ℕ}
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v n)
    (place : Fin n × Fin (3*7^v) ↪ Fin ambient) (a : RegisterBasis v n) (hWidth : 3*7^v ≤ reports)
    (b : Qubits n) :
    targetTerminalReplyOutput π keys (targetTerminalPacketOrder n) (literalTerminalPaddedReport (reports := reports) place a) =
      some (List.ofFn b) ↔ decodeRegisterZ v n π keys a = some b := by
  have hWord :
      targetTerminalReplyOutput π keys (targetTerminalPacketOrder n) (literalTerminalPaddedReport (reports := reports) place a) =
        targetTerminalOutput (List.ofFn fun j : Fin n => MeasurementBasis.z.decode v π (keys j) (a j)) := by
    unfold targetTerminalReplyOutput
    apply congrArg
    apply List.ext_getElem
    · simp only [List.length_ofFn,targetTerminalPacketOrder]
    · intro j hj hj'
      simp only [List.getElem_ofFn,literalTerminalPaddedReport_packet place a hWidth]
      let i : Fin (targetTerminalPacketOrder n).length := ⟨j,by simpa only [List.length_ofFn] using hj⟩
      have h := targetTerminalPacketOrder_get i
      exact congrArg (fun q => MeasurementBasis.z.decode v π (keys q) (a q)) h
  rw [hWord,targetTerminalOutput_eq_some_iff,List.map_ofFn,List.ofFn_inj,funext_iff,decodeRegisterZ_eq_some]
  rfl

/-- At a fixed original terminal report, the actual shared circuit
projector keeps the measured basis label and acts on no reference wire. -/
theorem literalTerminalPaddedReport_project {v n ambient gates reports : ℕ}
    (place : Fin n × Fin (3*7^v) ↪ Fin ambient) (a raw : RegisterBasis v n) (hWidth : 3*7^v ≤ reports)
    (ψ : RegisterBasis v n → AmbientPacketReference place → ℂ) (r : AmbientPacketReference place) :
    (targetTerminalEvalRecords (gates := gates) place (targetTerminalPacketOrder n)
      (literalTerminalPaddedReport (reports := reports) place raw)).foldl
        sharedEvalCoreStep (ambientPacketState place ψ) ((ambientPacketBasis place).symm (a,r)) =
      if a = raw then ψ a r else 0 := by
  rw [targetTerminalEvalRecords_apply]
  have hEmit :
      (fun i : Fin (targetTerminalPacketOrder n).length =>
        evalReport (nativePacketReadEval .z (targetTerminalPacketPlace place ((targetTerminalPacketOrder n)[i])))
          reports ((ambientPacketBasis place).symm (a,r))) =
      literalTerminalPaddedReport place a := by
    funext i
    exact targetTerminalEmit_eq_of_basis place _ (by simp only [Equiv.apply_symm_apply])
  rw [hEmit]
  simp only [(literalTerminalPaddedReport_injective place hWidth).eq_iff,ambientPacketState,Equiv.apply_symm_apply]

/-- The decoded reference density of a single literal raw path equals
the sharp fixed-raw terminal Pauli branch. The reference may include
unmeasured compiler wires and unrelated ciphertext systems. -/
theorem literalTerminalDecodedDensity_eq {v n ambient gates reports : ℕ}
    (π : Equiv.Perm (Positions v)) (errors keys : RegisterKeys v n)
    (place : Fin n × Fin (3*7^v) ↪ Fin ambient) (raw : RegisterBasis v n)
    (hWidth : 3*7^v ≤ reports) (ψ : Qubits n → AmbientPacketReference place → ℂ) (b : Qubits n) :
    let padded := literalTerminalPaddedReport (reports := reports) place raw
    let input := ambientPacketState place (terminalAttackedRegister π errors keys ψ)
    let branch := (targetTerminalEvalRecords (gates := gates) place (targetTerminalPacketOrder n) padded).foldl sharedEvalCoreStep input
    (if targetTerminalReplyOutput π keys (targetTerminalPacketOrder n) padded = some (List.ofFn b) then
      ∑ a : RegisterBasis v n, let ξ (r : AmbientPacketReference place) := branch ((ambientPacketBasis place).symm (a,r))
        Matrix.vecMulVec ξ (star ξ)
    else 0) = terminalAttackedDecodedDensity π errors keys ψ raw b := by
  intro padded input branch
  rw [if_congr (literalTerminalPaddedReport_decoder π keys place raw hWidth b) rfl rfl]
  unfold terminalAttackedDecodedDensity
  congr 1
  have hTerm (a : RegisterBasis v n) :
      (let ξ (r : AmbientPacketReference place) := branch ((ambientPacketBasis place).symm (a,r))
       Matrix.vecMulVec ξ (star ξ)) =
      if a = raw then Matrix.vecMulVec (terminalAttackedRegister π errors keys ψ raw)
        (star (terminalAttackedRegister π errors keys ψ raw)) else 0 := by
    ext r s
    change branch ((ambientPacketBasis place).symm (a,r)) *
        star (branch ((ambientPacketBasis place).symm (a,s))) = _
    have hProject (z : AmbientPacketReference place) :
        branch ((ambientPacketBasis place).symm (a,z)) =
          if a = raw then terminalAttackedRegister π errors keys ψ a z else 0 :=
      literalTerminalPaddedReport_project place a raw hWidth _ z
    rw [hProject,hProject]
    by_cases h : a = raw
    · subst a
      simp only [if_true,Matrix.vecMulVec_apply,Pi.star_apply]
    · simp [h]
  simp only [hTerm,Finset.sum_ite_eq',Finset.mem_univ,if_true]

end QSampVerif
