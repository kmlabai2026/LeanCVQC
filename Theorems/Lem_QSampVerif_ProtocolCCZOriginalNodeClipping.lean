import Theorems.Lem_QSampVerif_ProtocolCCZLiteralAcceptedTrajectory

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity TrapCode CCZInjection Distillation

private theorem reportPrefix_length {width : ℕ} {raw padded : Str}
    (h : raw.take width = padded.take width) : width ≤ raw.length ↔ width ≤ padded.length := by
  have hLen := congrArg List.length h
  simp only [List.length_take] at hLen
  omega

private theorem reportPrefix_bits {width : ℕ} {raw padded : Str}
    (h : raw.take width = padded.take width) :
    (fun j : Fin width => raw.getD j.val false) = fun j => padded.getD j.val false := by
  funext j
  have he := congrArg (fun a : Str => a.getD j.val false) h
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt j.isLt] using he

/-- A Section 10 original round sees precisely the accepted report prefix.
Its width comparison also agrees for short replies. -/
theorem CCZGlobalPreparationLayout.roundAdvance_prefix_congr {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (hDigits : ∀ d ∈ P.keys,d.length ≤ 2) (k : Fin cczDistillationNodeRounds)
    (raw padded : Str) (state : NativeCCZKeyState v)
    (h : raw.take (cczDistillationVerifiedWidth v k) = padded.take (cczDistillationVerifiedWidth v k)) :
    P.roundAdvance split tracks node first π orders hDigits k raw state =
      P.roundAdvance split tracks node first π orders hDigits k padded state := by
  classical
  unfold CCZGlobalPreparationLayout.roundAdvance
  unfold cczDistillationVerifiedWidth at h
  cases hr : cczDistillationRoundAt k <;> rw [hr] at h <;> dsimp only at h <;> try rfl
  · exact nativeCCZUseAdvance_prefix_congr _ _ _ _ _ _ _ _ _ _ _ h
  · dsimp only
    unfold nativeCCZAuthenticatedSyndromeKeys
    have hWidth := reportPrefix_length h
    rw [reportPrefix_bits h]
    by_cases hr : 36*(3*7^v) ≤ raw.length
    · simp only [hr,hWidth.mp hr,true_and]
    · have hp : ¬36*(3*7^v) ≤ padded.length := fun hp => hr (hWidth.mpr hp)
      simp only [hr,hp,false_and,if_false]
  · dsimp only
    unfold nativeCCZAuthenticatedHKeys
    have hWidth := reportPrefix_length h
    rw [reportPrefix_bits h]
    by_cases hr : 2*(3*7^v) ≤ raw.length
    · simp only [if_pos hr,if_pos (hWidth.mp hr)]
    · have hp : ¬2*(3*7^v) ≤ padded.length := fun hp => hr (hWidth.mpr hp)
      simp only [if_neg hr,if_neg hp]

/-- Replace the report words of a complete typed node trajectory by other raw
words with the same inspected prefixes. The initial and final actual states are preserved. -/
theorem CCZGlobalPreparationLayout.nodeTrajectory_prefix_congr {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (hDigits : ∀ d ∈ P.keys,d.length ≤ 2) (raw padded : Fin cczDistillationNodeRounds → Str)
    (state : Fin (cczDistillationNodeRounds+1) → NativeCCZKeyState v)
    (h : ∀ k, (raw k).take (cczDistillationVerifiedWidth v k) = (padded k).take (cczDistillationVerifiedWidth v k))
    (steps : ∀ k, P.roundAdvance split tracks node first π orders hDigits k (padded k) (state k.castSucc) = some (state k.succ)) :
    ∀ k, P.roundAdvance split tracks node first π orders hDigits k (raw k) (state k.castSucc) = some (state k.succ) :=
  fun k => (P.roundAdvance_prefix_congr split tracks node first π orders hDigits k (raw k) (padded k) (state k.castSucc) (h k)).trans (steps k)

end QSampVerif.TriorthogonalCCZ
