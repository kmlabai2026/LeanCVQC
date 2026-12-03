import Theorems.Lem_QSampVerif_CCZNativeHonestSyndrome
import Theorems.Lem_QSampVerif_CCZNativeHonestDecoderStep
import Theorems.Lem_QSampVerif_InteractionProbabilities

set_option autoImplicit false
set_option maxRecDepth 10100
set_option maxHeartbeats 4400000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection
open scoped Classical

noncomputable section

private theorem strictProjectiveMass {n : ℕ} {Raw : Type} [Fintype Raw]
    (C : Layered n) (read : Qubits n → Raw) (strict : Raw → Prop) [DecidablePred strict] (input : QState n)
    (hReject : ∀ x, ¬strict (read x) → runLayered C input x = 0) :
    (∑ a, if strict a then bornWeight (fun x => @ite ℂ (read x = a) (Classical.propDecidable _) (runLayered C input x) 0) else 0) =
      bornWeight input := by
  let branch (a : Raw) : QState n := fun x => @ite ℂ (read x = a) (Classical.propDecidable _) (runLayered C input x) 0
  have hAll : (∑ a, if strict a then bornWeight (branch a) else 0) = ∑ a, bornWeight (branch a) := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : strict a
    · rw [if_pos h]
    · have hz : branch a = 0 := by
        funext x
        unfold branch
        by_cases hx : read x = a
        · rw [if_pos hx,hReject x (hx.symm ▸ h)]
          rfl
        · exact if_neg hx
      simp [h,hz,bornWeight]
  rw [show (∑ a, if strict a then bornWeight (fun x => @ite ℂ (read x = a) (Classical.propDecidable _) (runLayered C input x) 0) else 0) =
    ∑ a, if strict a then bornWeight (branch a) else 0 from rfl,hAll]
  unfold bornWeight
  rw [Finset.sum_comm]
  trans ∑ x : Qubits n, ‖runLayered C input x‖ ^ 2
  · apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_eq_single (read x)]
    · simp only [branch,if_true]
    · intro a _ ha
      simp only [branch,if_neg (Ne.symm ha),norm_zero,zero_pow (by decide : 2 ≠ 0)]
    · simp
  · exact runLayered_preserves_born_weight C input

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- The strict physical syndrome projectors on the original placed
78-packet command exhaust its complete input weight. -/
theorem syndromeEval_strict_weight {Ref : Type*}
    (memory : AmbientPacketReference (P.syndromePlace node member) → Ref)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 78) (ψ : Blocks Logical → Ref → ℂ) :
    let place := P.syndromePlace node member
    let input := ambientPacketState place (fun a r => encodeRegister v 78 π keys
      (initializedSyndromeState (fun y t => encodeThree ψ (transversalBasis y) t)) a (memory r))
    let circ := (nativeSyndromeEval place).circ
    let read := P.syndromeBasisReport node member
    let accept := zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys keys))
    (∑ a : SyndromeRegisters (Report v), if accept a then
      bornWeight (fun x => @ite ℂ (read x = a) (Classical.propDecidable _) (runLayered circ input x) 0) else 0) = bornWeight input := by
  intro place input circ read accept
  apply strictProjectiveMass circ read (fun a => accept a) input
  intro x hx
  have h := P.syndromeEval_honest_factor node member memory π keys ψ x
  dsimp only at h
  change runLayered circ input x = _ at h
  rw [h, honestSyndrome_reject_zero v π (syndromeReportKeys (runSyndromeKeys keys)) (read x) hx,zero_mul]

/-- Every original decoder Bell cut carries the full authenticated
input mass through its accepted fine-grained reports. -/
theorem decoderHEval_strict_weight {Ref : Type*} (g : Fin 11)
    (memory : AmbientPacketReference (P.decoderBellPlace node member g) → Ref)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (round : Fin cczDistillationNodeRounds)
    (hRound : cczDistillationRoundAt round = .decoderH g)
    (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v)) (keys : RegisterKeys v 42)
    (ψ : Qubits 42 → Ref → ℂ) :
    let place := P.decoderBellPlace node member g
    let input := P.decoderHInput node member g memory π first second (encodeRegister v 42 π keys ψ)
    let circ := (nativeBellReadEval (pairs := 1) place).circ
    let read (x : Qubits ambient) : BellRecord v := ((ambientPacketBasis place x).1 0,(ambientPacketBasis place x).1 1)
    let accept (a : BellRecord v) := (decodeBell v π (keys (decoderHData g)) first a).isSome
    (∑ a : BellRecord v, if accept a then bornWeight (fun x => @ite ℂ (read x = a) (Classical.propDecidable _) (runLayered circ input x) 0) else 0) =
      bornWeight input := by
  intro place input circ read accept
  apply strictProjectiveMass circ read (fun a => accept a) input
  intro x hx
  have h := (P.roundEval_decoderH_honestFactor node member g memory split tracks round hRound π first second keys ψ x).2
  have hn : decodeBell v π (keys (decoderHData g)) first (read x) = none := by
    cases he : decodeBell v π (keys (decoderHData g)) first (read x) with
    | none => rfl
    | some b => exact (hx (by unfold accept; rw [he]; rfl)).elim
  change decodeBell v π (keys (decoderHData g)) first
    ((ambientPacketBasis (P.decoderBellPlace node member g) x).1 0,
      (ambientPacketBasis (P.decoderBellPlace node member g) x).1 1) = none at hn
  rw [hn] at h
  exact h

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
