import Theorems.Lem_QSampVerif_NativeSharedCoreFactors
import Theorems.Lem_QSampVerif_CCZNativeCompactPlacement
import Theorems.Lem_QSampVerif_ProtocolTargetCCZSharedReadout

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode HonestSourceEval TriorthogonalCCZ
open NativeEvalProgram Steane

noncomputable section

/-- A packet's native gates and ordered readout preserve every resource
amplitude depending on wires outside that packet placement. -/
theorem sharedEvalCoreStep_packet_factor {roles width ambient gates reports : ℕ}
    (ops : List (PacketGate roles)) (reads : List (Fin roles))
    (place : Fin roles × Fin width ↪ Fin ambient) (raw : Qubits reports)
    (hGates : ops.length*width ≤ gates) (ψ factor : QState ambient)
    (hOutside : ∀ x y : Qubits ambient, (∀ j ∉ Set.range place, x j = y j) → factor x = factor y) :
    let E := packetCliffordEval ops reads place
    let record : SharedEvalRecord ambient gates reports := ⟨E,le_rfl,(packetCliffordEval_sizes ops reads place).1.le.trans hGates,raw⟩
    sharedEvalCoreStep (fun x => factor x * ψ x) record =
      fun x => factor x * sharedEvalCoreStep ψ record x := by
  intro E record
  let loc : Fin roles × Fin width ↪ Fin (roles*width) := finProdFinEquiv.toEmbedding
  let e := finProdFinEquiv.symm.toEmbedding.trans place
  let F := packetCliffordEval ops reads loc
  let small : SharedEvalRecord (roles*width) gates reports := ⟨F,le_rfl,
    (packetCliffordEval_sizes ops reads loc).1.le.trans hGates,raw⟩
  have hPlace : loc.trans e = place := by
    apply Function.Embedding.ext
    intro p
    exact congrArg place (finProdFinEquiv.symm_apply_apply p)
  have hEval : E = fullEval (embedCircuit e F.circ) (F.outW.map e) := by
    change packetCliffordEval ops reads place = _
    rw [← hPlace]
    change EvalCircuit.mk ambient (packetCliffordEval ops reads (loc.trans e)).circ
      (packetCliffordEval ops reads (loc.trans e)).outW = _
    rw [embeddedPacketCircuit,embeddedPacketOutputs]
  have hRecord : small.Placed e record := small.placed_of_embed e record hEval rfl
  apply hRecord.step_factor ψ factor
  intro x y hEq
  exact hOutside x y (fun j hj => hEq j (fun ⟨i,hi⟩ => hj ⟨finProdFinEquiv.symm i,hi⟩))

/-- Every target CCZ cut leaves the same future-resource factor on the
original wires outside the entire injection bank. -/
theorem targetCCZSharedUsePrefix_factor {v ambient gates reports : ℕ}
    (place : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (member : Fin 10 → Fin 3 → Bool)
    (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hGates : ∀ s, (cczUseReadGateWord s).length*(3*7^v) ≤ gates)
    (ψ factor : QState ambient)
    (hOutside : ∀ x y : Qubits ambient, (∀ j ∉ Set.range place, x j = y j) → factor x = factor y)
    (s : Fin 11) :
    targetCCZSharedUsePrefix place split tracks member raw hCount hGates (fun x => factor x * ψ x) s =
      fun x => factor x * targetCCZSharedUsePrefix place split tracks member raw hCount hGates ψ s x := by
  induction s using Fin.induction with
  | zero => rfl
  | succ s ih =>
    unfold targetCCZSharedUsePrefix at ih ⊢
    rw [Fin.induction_succ,Fin.induction_succ,ih]
    let reading := targetCCZReadPlacement split tracks (member s) s place
    let bits := paddedOutcome (hCount s) ((nativeRawPacketEquiv v _).symm (raw s))
    apply sharedEvalCoreStep_packet_factor (cczUseReadGateWord s) (cczUseReadWord s) reading bits (hGates s)
    intro x y hEq
    apply hOutside x y
    intro j hj
    apply hEq j
    rintro ⟨⟨r,k⟩,he⟩
    exact hj ⟨(targetCCZReadAddress split tracks (member s) s r,k),he⟩

end

end QSampVerif
