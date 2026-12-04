import Theorems.Lem_QSampVerif_ProtocolCCZLiteralPrefix
import Theorems.Lem_QSampVerif_ProtocolCCZRunSend

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript CCZInjection
open scoped Classical

/-- The number of reply bits actually inspected at each original
distillation round. The encoder and outer decoder have no measured
feedback, and unused raw reply bits remain in the original transcript. -/
def cczDistillationVerifiedWidth (v : ℕ) (k : Fin cczDistillationNodeRounds) : ℕ :=
  match cczDistillationRoundAt k with
  | .outerEncoder => 0
  | .use _ stage => nativeCCZUseFeedbackPackets stage*(3*7^v)
  | .syndrome => 36*(3*7^v)
  | .outerDecoder => 0
  | .decoderH _ => 2*(3*7^v)

namespace CCZGlobalPreparationLayout

theorem roundAdvance_width_of_some {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (TrapCode.Positions v)) (orders : List Bool)
    (hDigits : ∀ k ∈ P.keys,k.length ≤ 2) (k : Fin cczDistillationNodeRounds) (raw : Str)
    (s t : NativeCCZKeyState v) (h : P.roundAdvance split tracks node first π orders hDigits k raw s = some t) :
    cczDistillationVerifiedWidth v k ≤ raw.length := by
  unfold cczDistillationVerifiedWidth
  unfold CCZGlobalPreparationLayout.roundAdvance at h
  cases hRound : cczDistillationRoundAt k <;> rw [hRound] at h
  · exact Nat.zero_le _
  · exact nativeCCZUseAdvance_width_of_some split tracks π s _ _ _ _ _ raw t h
  · by_contra hShort
    simp [NativeCCZPlacedUse.applyPatch,nativeCCZAuthenticatedSyndromeKeys,hShort] at h
  · exact Nat.zero_le _
  · by_contra hShort
    simp [NativeCCZPlacedUse.applyPatch,nativeCCZAuthenticatedHKeys,hShort] at h

end CCZGlobalPreparationLayout

namespace NativeCCZRun

theorem advance_width_of_some {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (j : ℕ) (hJ : j < R.horizon) (raw : Str) (s t : NativeCCZKeyState v)
    (h : R.advance split tracks j raw s = some t) :
    cczDistillationVerifiedWidth v (R.localRound j hJ) ≤ raw.length := by
  unfold NativeCCZRun.advance at h
  rw [dif_pos hJ] at h
  exact CCZGlobalPreparationLayout.roundAdvance_width_of_some _ split tracks _ _ R.π R.orders _ _ raw s t h

/-- Invert an accepted original CCZ transcript into its complete
chronological typed trajectory. Each step uses the clipped literal
reply, wide enough for its authenticated fields. -/
theorem stateAt_literal_acceptedTrajectory {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start cap count : ℕ) (tr : Transcript) (hTime : start+count ≤ tr.length) (hCount : count ≤ R.horizon)
    (last : NativeCCZKeyState v)
    (hLast : R.stateAt split tracks start cap (tr.take (start+count)) = some last) :
    let raw (r : ℕ) := ((((tr[start+r]?).map Prod.snd).getD []).take cap)
    ∃ trace : ℕ → NativeCCZKeyState v,
      trace 0 = NativeCCZKeyState.initial ambient R.nodes ∧ trace count = last ∧
      (∀ k ≤ count, R.stateAt split tracks start cap (tr.take (start+k)) = some (trace k)) ∧
      (∀ k (hk : k < count),
        R.advance split tracks k (raw k) (trace k) = some (trace (k+1)) ∧
          cczDistillationVerifiedWidth v (R.localRound k (hk.trans_le hCount)) ≤ (raw k).length) := by
  intro raw
  let state (k : ℕ) := R.stateAt split tracks start cap (tr.take (start+k))
  have hSome : ∀ k ≤ count, (state k).isSome = true := by
    apply Nat.decreasingInduction (motive := fun k (_ : k ≤ count) => (state k).isSome = true)
    · intro j hj hNext
      have h := R.stateAt_literal_next split tracks start cap j tr (by omega) (hj.trans_le hCount)
      change state (j+1) = (state j).bind (R.advance split tracks j (raw j)) at h
      cases e : state j with
      | none =>
        rw [e,Option.bind_none] at h
        rw [h] at hNext
        contradiction
      | some _ => rfl
    · rw [show state count = some last from hLast]
      rfl
  let trace (k : ℕ) := (state k).getD (NativeCCZKeyState.initial ambient R.nodes)
  have hState (k : ℕ) (hk : k ≤ count) : state k = some (trace k) := by
    cases h : state k with
    | none =>
      have hh := hSome k hk
      rw [h] at hh
      contradiction
    | some x =>
      simp only [trace,h,Option.getD_some]
  have hBase : state 0 = some (NativeCCZKeyState.initial ambient R.nodes) := by
    have hCut := show start ≤ tr.length by omega
    simp only [state,NativeCCZRun.stateAt,Nat.add_zero,List.length_take,min_eq_left hCut,Nat.sub_self,Nat.zero_min,
      List.range_zero,List.foldl_nil]
  refine ⟨trace,Option.some.inj ((hState 0 (Nat.zero_le _)).symm.trans hBase),
    Option.some.inj ((hState count le_rfl).symm.trans hLast),hState,?_⟩
  intro k hk
  have hStep := R.stateAt_literal_next split tracks start cap k tr (by omega) (hk.trans_le hCount)
  change state (k+1) = (state k).bind (R.advance split tracks k (raw k)) at hStep
  rw [hState k hk.le,hState (k+1) hk,Option.bind_some] at hStep
  exact ⟨hStep.symm,R.advance_width_of_some split tracks k (hk.trans_le hCount) (raw k) _ _ hStep.symm⟩

end NativeCCZRun

end QSampVerif.TriorthogonalCCZ
