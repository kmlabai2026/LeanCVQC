import Theorems.Lem_QSampVerif_ProtocolTargetHadamardPath
import Theorems.Lem_QSampVerif_ProtocolTargetCCZSharedReadout

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection TriorthogonalCCZ NativeEvalProgram
open scoped BigOperators

/-- A complete native H report is precisely the two original Bell packet
words in read order. -/
def nativeHadamardRawEquiv (v : ℕ) : Qubits (2*(3*7^v)) ≃ BellRecord v :=
  (nativeRawPacketEquiv v 2).trans (finTwoArrowEquiv (Report v))

theorem nativeHadamardRawEquiv_apply {v : ℕ} (raw : Qubits (2*(3*7^v))) :
    nativeHadamardRawEquiv v raw = nativeBellRawPair (pairs := 1) raw 0 := rfl

/-- The reply stored in the public transcript consists of the native
Bell readout followed by zero bits to the public reply width. -/
noncomputable def targetHadamardPaddedReply {v reports : ℕ} (hCount : 2*(3*7^v) ≤ reports) :
    BellRecord v ↪ Qubits reports :=
  (nativeHadamardRawEquiv v).symm.toEmbedding.trans (paddedOutcome hCount)

theorem targetHadamardPaddedReply_prefix {v reports : ℕ} (hCount : 2*(3*7^v) ≤ reports) (raw : BellRecord v) :
    nativeBellRawPair (pairs := 1) (fun j => (List.ofFn (targetHadamardPaddedReply hCount raw)).getD j.val false) 0 = raw := by
  have hEq : (fun j : Fin (2*(3*7^v)) => (List.ofFn (targetHadamardPaddedReply hCount raw)).getD j.val false) =
      (nativeHadamardRawEquiv v).symm raw := by
    funext j
    have hFit : j.val < (List.ofFn (targetHadamardPaddedReply hCount raw)).length := by
      rw [List.length_ofFn]
      exact j.isLt.trans_le hCount
    rw [List.getD_eq_getElem _ _ hFit,List.getElem_ofFn]
    change (if hj : j.val < 2*(3*7^v) then (nativeHadamardRawEquiv v).symm raw ⟨j.val,hj⟩ else false) =
      (nativeHadamardRawEquiv v).symm raw j
    rw [dif_pos j.isLt]
  rw [hEq,← nativeHadamardRawEquiv_apply,Equiv.apply_symm_apply]

/-- The target H command's full literal output is the canonical padded
record of the ambient basis bits on the measured wires. -/
theorem targetHadamardPaddedReply_native {v ambient reports : ℕ} (hCount : 2*(3*7^v) ≤ reports)
    (place : Fin 2 × Fin (3*7^v) ↪ Fin ambient) (x : Qubits ambient) :
    evalReport (nativeBellReadEval (pairs := 1) place) reports x =
      targetHadamardPaddedReply hCount ((ambientPacketBasis place x).1 0,(ambientPacketBasis place x).1 1) := by
  let E := nativeBellReadEval (pairs := 1) place
  have hWidth : E.outW.length = 2*(3*7^v) := by
    simpa only [E,nativeBellReadEval,List.length_finRange] using
      (packetCliffordEval_sizes (nativeBellReadGateWord 1) (List.finRange (1*2)) place).2
  rw [evalReport_isPadded E hWidth hCount x]
  apply congrArg (paddedOutcome hCount)
  apply (nativeHadamardRawEquiv v).injective
  change nativeHadamardRawEquiv v (evalReport (nativeBellReadEval (pairs := 1) place) (2*(3*7^v)) x) =
    nativeHadamardRawEquiv v ((nativeHadamardRawEquiv v).symm
      ((ambientPacketBasis place x).1 0,(ambientPacketBasis place x).1 1))
  rw [Equiv.apply_symm_apply,nativeHadamardRawEquiv_apply]
  exact congrFun (nativeBellReadEval_rawPairs (pairs := 1) place x) 0

/-- Any reply with noncanonical padding projects the honest H command
to the zero vector. -/
theorem targetHadamardPaddedReply_outside {v ambient gates reports : ℕ}
    (hCount : 2*(3*7^v) ≤ reports) (place : Fin 2 × Fin (3*7^v) ↪ Fin ambient)
    (reply : Qubits reports) (hReply : reply ∉ Set.range (targetHadamardPaddedReply hCount))
    (ψ : QState ambient) :
    let E := nativeBellReadEval (pairs := 1) place
    ∀ hGates : E.circ.flatten.length ≤ gates,
      sharedEvalCoreStep ψ (⟨E,le_rfl,hGates,reply⟩ : SharedEvalRecord ambient gates reports) = 0 := by
  classical
  intro E hGates
  funext x
  trans (if evalReport E reports x = reply then runLayered E.circ ψ x else 0)
  · exact sharedEvalCoreStep_fullWidth E hGates reply ψ x
  exact if_neg fun he => hReply ⟨_,(targetHadamardPaddedReply_native hCount place x).symm.trans he⟩

/-- The literal padded H instrument has total accepted coefficient one,
using exactly the original two Bell packets and their private masks. -/
theorem targetHadamardPaddedReply_weight {v reports : ℕ} (hCount : 2*(3*7^v) ≤ reports)
    (π : Equiv.Perm (Positions v)) (input first second : Pad (Positions v)) :
    (∑ reply : Qubits reports, if reply ∈ Set.range (targetHadamardPaddedReply hCount) then
      ‖authenticatedHadamardScale v π input first second
        (nativeBellRawPair (pairs := 1) (fun j => (List.ofFn reply).getD j.val false) 0)‖ ^ 2 else 0) = 1 := by
  classical
  let e := targetHadamardPaddedReply hCount
  let f (reply : Qubits reports) := if reply ∈ Set.range e then
    ‖authenticatedHadamardScale v π input first second
      (nativeBellRawPair (pairs := 1) (fun j => (List.ofFn reply).getD j.val false) 0)‖ ^ 2 else 0
  let image := Finset.univ.map e
  change ∑ reply, f reply = _
  have hSum : (∑ reply ∈ image, f reply) = ∑ reply, f reply := by
    apply Finset.sum_subset (Finset.subset_univ image)
    intro reply _ hOutside
    exact if_neg fun ⟨raw,he⟩ => hOutside (Finset.mem_map.mpr ⟨raw,Finset.mem_univ _,he⟩)
  rw [← hSum]
  change (∑ reply ∈ Finset.univ.map e, f reply) = 1
  rw [Finset.sum_map,← authenticatedHadamardScale_weight v π input first second]
  apply Finset.sum_congr rfl
  intro raw _
  have he : e raw ∈ Set.range e := ⟨raw,rfl⟩
  simp only [f,if_pos he,e,targetHadamardPaddedReply_prefix]

end QSampVerif
