import Theorems.Lem_QSampVerif_NativeAdaptiveTranscript
import Theorems.Lem_QSampVerif_NativeAdaptiveEffect

set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

noncomputable section

private theorem adaptivePath_sharedSuffix (P : Prover) (A B : Transcript → Str) (i k : ℕ)
    (p q : Transcript) (a : Path P i k) (ψ : QState P.n)
    (hSend : ∀ tail : Transcript, tail.length < k → A (p ++ tail) = B (q ++ tail)) :
    ∃ tail : Transcript, ∃ φ : QState P.n, tail.length = k ∧
      adaptivePath P A i k a p ψ = (p ++ tail,φ) ∧ adaptivePath P B i k a q ψ = (q ++ tail,φ) := by
  induction k generalizing i p q ψ with
  | zero => exact ⟨[],ψ,rfl,by simp [adaptivePath],by simp [adaptivePath]⟩
  | succ k ih =>
    obtain ⟨a,rest⟩ := a
    have hWord : A p = B q := by simpa only [List.append_nil] using hSend [] (Nat.zero_lt_succ k)
    let s := P.steps[i]?
    let row := (A p,reply s a)
    have hTail (tail : Transcript) (h : tail.length < k) :
        A ((p ++ [row]) ++ tail) = B ((q ++ [row]) ++ tail) := by
      simpa only [List.append_assoc] using hSend ([row] ++ tail) (by simp only [List.length_append,List.length_singleton]; omega)
    obtain ⟨tail,φ,hLen,hA,hB⟩ := ih (i+1) (p ++ [row]) (q ++ [row]) rest (response s (A p) ψ a) hTail
    refine ⟨row :: tail,φ,by simp [hLen],?_,?_⟩
    · simpa only [adaptivePath,s,row,List.append_assoc,List.singleton_append] using hA
    · simpa only [adaptivePath,s,row,hWord,List.append_assoc,List.singleton_append] using hB

/-- Changing an earlier transcript prefix leaves the remaining native
experiment identical when both controllers agree on every appended
message/report sequence. This holds for an arbitrary incoming vector. -/
theorem runFrom_congr_prefix (P : Prover) (A B : Transcript → Str) (okA okB : Transcript → Option Str)
    (z : Option Str) (i k : ℕ) (p q : Transcript) (ψ : QState P.n)
    (hSend : ∀ tail : Transcript, tail.length < k → A (p ++ tail) = B (q ++ tail))
    (hAccept : ∀ tail : Transcript, tail.length = k → okA (p ++ tail) = okB (q ++ tail)) :
    runFrom (adaptiveParty A okA) P z i k p ψ = runFrom (adaptiveParty B okB) P z i k q ψ := by
  rw [runFrom_eq_adaptivePaths,runFrom_eq_adaptivePaths]
  apply Finset.sum_congr rfl
  intro a _
  obtain ⟨tail,φ,hLen,hA,hB⟩ := adaptivePath_sharedSuffix P A B i k p q a ψ hSend
  simp only [hA,hB,hAccept tail hLen]

/-- Prefix congruence is equality of adaptive native effects, hence it
also holds on mixed states and on the marginals of entangled states. -/
theorem adaptiveEffect_congr_prefix (P : Prover) (A B : Transcript → Str) (okA okB : Transcript → Bool)
    (i k : ℕ) (p q : Transcript)
    (hSend : ∀ tail : Transcript, tail.length < k → A (p ++ tail) = B (q ++ tail))
    (hAccept : ∀ tail : Transcript, tail.length = k → okA (p ++ tail) = okB (q ++ tail)) :
    adaptiveEffect P A okA i k p = adaptiveEffect P B okB i k q := by
  induction k generalizing i p q with
  | zero =>
    have h : okA p = okB q := by simpa only [List.append_nil] using hAccept [] rfl
    simp only [adaptiveEffect,h]
  | succ k ih =>
    have hWord : A p = B q := by simpa only [List.append_nil] using hSend [] (Nat.zero_lt_succ k)
    have hRest (raw : Str) : adaptiveEffect P A okA (i+1) k (p ++ [(A p,raw)]) =
        adaptiveEffect P B okB (i+1) k (q ++ [(B q,raw)]) := by
      rw [← hWord]
      apply ih
      · intro tail h
        simpa only [List.append_assoc] using hSend ([(A p,raw)] ++ tail) (by simp only [List.length_append,List.length_singleton]; omega)
      · intro tail h
        simpa only [List.append_assoc] using hAccept ([(A p,raw)] ++ tail) (by simp only [List.length_append,List.length_singleton]; omega)
    rw [adaptiveEffect,adaptiveEffect]
    cases hStep : P.steps[i]? with
    | none => exact hRest []
    | some s =>
      apply Finset.sum_congr rfl
      intro a _
      rw [hRest (List.ofFn a),hWord]

theorem adaptiveEffect_zero_of_terminal_rejection (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool)
    (i k : ℕ) (p : Transcript) (h : ∀ tail : Transcript, tail.length = k → accept (p ++ tail) = false) :
    adaptiveEffect P next accept i k p = 0 := by
  induction k generalizing i p with
  | zero =>
    have h₀ : accept p = false := by simpa only [List.append_nil] using h [] rfl
    simp only [adaptiveEffect,h₀,Bool.false_eq_true,if_false]
  | succ k ih =>
    have hRest (raw : Str) : adaptiveEffect P next accept (i+1) k (p ++ [(next p,raw)]) = 0 := by
      apply ih
      intro tail hLen
      simpa only [List.append_assoc] using h ([(next p,raw)] ++ tail) (by simp only [List.length_append,List.length_singleton]; omega)
    rw [adaptiveEffect]
    cases hStep : P.steps[i]? with
    | none => exact hRest []
    | some s => simp only [hRest,Matrix.mul_zero,Matrix.zero_mul,Finset.sum_const_zero]

end

end QSampVerif.NativeFixedTranscript
