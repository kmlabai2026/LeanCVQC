import Theorems.Lem_QSampVerif_NativeQPIPWeightedEffectCongruence

set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 950000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- Commands only need to agree on prefixes with a possible accepted
completion. Every other branch contributes zero to the accepted effect. -/
theorem adaptiveEffect_congr_accepting_suffix (P : Prover) (A B : Transcript → Str)
    (okA okB : Transcript → Bool) (i k : ℕ) (left right : Transcript)
    (hSend : ∀ tail : Transcript, tail.length < k →
      (∃ extra : Transcript, (tail++extra).length = k ∧ okA (left++tail++extra) = true) →
      A (left++tail) = B (right++tail))
    (hAccept : ∀ tail : Transcript, tail.length = k → okA (left++tail) = okB (right++tail)) :
    adaptiveEffect P A okA i k left = adaptiveEffect P B okB i k right := by
  induction k generalizing i left right with
  | zero =>
    have h : okA left = okB right := by simpa only [List.append_nil] using hAccept [] rfl
    simp only [adaptiveEffect,h]
  | succ k ih =>
    by_cases hLive : ∃ tail : Transcript, tail.length = k+1 ∧ okA (left++tail) = true
    · have hWord : A left = B right := by
        simpa only [List.append_nil,List.nil_append] using hSend [] (Nat.zero_lt_succ k) (by simpa only [List.append_nil,List.nil_append] using hLive)
      have hRest (raw : Str) : adaptiveEffect P A okA (i+1) k (left ++ [(A left,raw)]) =
          adaptiveEffect P B okB (i+1) k (right ++ [(B right,raw)]) := by
        rw [← hWord]
        apply ih
        · intro tail hLen hWitness
          obtain ⟨extra,hLength,hPass⟩ := hWitness
          let pre := [(A left,raw)] ++ tail
          have hPre : pre.length < k+1 := by simp only [pre,List.length_append,List.length_singleton]; omega
          have hTotal : (pre++extra).length = k+1 := by
            simp only [pre,List.append_assoc,List.length_append,List.length_singleton]
            simp only [List.length_append] at hLength
            omega
          have hGood : okA (left++pre++extra) = true := by simpa only [pre,List.append_assoc] using hPass
          simpa only [pre,List.append_assoc] using hSend pre hPre ⟨extra,hTotal,hGood⟩
        · intro tail h
          simpa only [List.append_assoc] using
            hAccept ([(A left,raw)] ++ tail) (by simp only [List.length_append,List.length_singleton]; omega)
      rw [adaptiveEffect,adaptiveEffect]
      cases hStep : P.steps[i]? with
      | none => exact hRest []
      | some s =>
        apply Finset.sum_congr rfl
        intro a _
        rw [hRest (List.ofFn a),hWord]
    · have hReject (tail : Transcript) (hLen : tail.length = k+1) : okA (left++tail) = false :=
        Bool.eq_false_of_not_eq_true (fun h => hLive ⟨tail,hLen,h⟩)
      have hReject' (tail : Transcript) (hLen : tail.length = k+1) : okB (right++tail) = false :=
        (hAccept tail hLen).symm.trans (hReject tail hLen)
      rw [adaptiveEffect_zero_of_terminal_rejection P A okA i (k+1) left hReject,
        adaptiveEffect_zero_of_terminal_rejection P B okB i (k+1) right hReject']

/-- Two suffixes have the same weighted accepted-output effect if their
terminal symbols coincide and their messages coincide on all prefixes
that can lead to an accepted terminal symbol. -/
theorem nativeAcceptedWeightedEffect_congr_accepting_suffix {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (A B : Transcript → Str) (outA outB : Transcript → Option O)
    (i k : ℕ) (left right : Transcript) (weight : O → ℝ)
    (hSend : ∀ tail : Transcript, tail.length < k →
      (∃ extra : Transcript, (tail++extra).length = k ∧ (outA (left++tail++extra)).isSome = true) →
      A (left++tail) = B (right++tail))
    (hAccept : ∀ tail : Transcript, tail.length = k → outA (left++tail) = outB (right++tail)) :
    nativeAcceptedWeightedEffect P A outA i k left weight = nativeAcceptedWeightedEffect P B outB i k right weight := by
  unfold nativeAcceptedWeightedEffect
  apply Finset.sum_congr rfl
  intro o _
  congr 1
  apply adaptiveEffect_congr_accepting_suffix P A B _ _ i k left right
  · intro tail hLen hLive
    obtain ⟨extra,hExtra,hOut⟩ := hLive
    exact hSend tail hLen ⟨extra,hExtra,by rw [of_decide_eq_true hOut]; rfl⟩
  · intro tail hLen
    simp only [hAccept tail hLen]

end QSampVerif.NativeFixedTranscript
