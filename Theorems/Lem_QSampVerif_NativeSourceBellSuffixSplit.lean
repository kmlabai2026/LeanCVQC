import Theorems.Lem_QSampVerif_NativeAcceptedDistinguisherEffect

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

/-- Isolate the original Bell round before the compiled suffix. Source
score tests may be enforced by a separate guard. The fixed Bell command
only needs to agree with the original verifier on the guarded branch. -/
theorem acceptedExpectation_split_guarded_first (D : QDistinguisher) (V : ClassicalVerifier) (P : Prover)
    (x tape : Str) (start rounds width : ℕ) (history : Transcript) (ψ : QState P.n)
    (guard : Bool) (message : Str)
    (hScore : ∀ tail : Transcript, tail.length = rounds+1 →
      (V.output (V.view x tape (history++tail))).isSome = true → guard = true)
    (hMessage : guard = true → (V.next (V.view x tape history)).take (V.msgBound x) = message)
    (hWidth : ∀ tail : Transcript, tail.length = rounds+1 → ∀ s,
      V.output (V.view x tape (history++tail)) = some s → s.length = width) :
    acceptedExpectation D (fun z => (verifierAcceptedSuffix V P x tape start (rounds+1) history (Matrix.vecMulVec ψ (star ψ)) z).re) =
      if guard then ∑ b : Outcome P.steps[start]?,
        let left := history++[(message,reply P.steps[start]? b)]
        let live := response P.steps[start]? message ψ b
        acceptedExpectation D (fun z => (verifierAcceptedSuffix V P x tape (start+1) rounds left (Matrix.vecMulVec live (star live)) z).re)
      else 0 := by
  let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
  let output (tr : Transcript) := V.output (V.view x tape tr)
  have hExpand (i k : ℕ) (tr : Transcript) (φ : QState P.n)
      (hAt : ∀ tail : Transcript, tail.length = k → ∀ s, output (tr++tail) = some s → s.length = width) :
      acceptedExpectation D (fun z => (verifierAcceptedSuffix V P x tape i k tr (Matrix.vecMulVec φ (star φ)) z).re) =
        ∑ p : Path P i k, let leaf := adaptivePath P next i k p tr φ
          let o := output leaf.1
          if o.isSome then D.accept o*bornWeight leaf.2 else 0 :=
    (acceptedExpectation_verifierAcceptedSuffix D V P x tape i k width tr (Matrix.vecMulVec φ (star φ)) hAt).trans
      (acceptedDistinguisher_effect_dyad D width P next output i k tr φ hAt)
  rw [hExpand start (rounds+1) history ψ hWidth]
  by_cases hg : guard = true
  · rw [if_pos hg]
    change (∑ p : Outcome P.steps[start]? × Path P (start+1) rounds,
      let leaf := adaptivePath P next start (rounds+1) p history ψ
      let o := output leaf.1
      if o.isSome then D.accept o*bornWeight leaf.2 else 0) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    let packet := (message,reply P.steps[start]? b)
    let live := response P.steps[start]? message ψ b
    have hLater (tail : Transcript) (hLen : tail.length = rounds) (s : Str)
        (hs : output ((history++[packet])++tail) = some s) : s.length = width := by
      have hl : ([packet]++tail).length = rounds+1 := by
        simp only [List.length_append,List.length_singleton,hLen]
        omega
      apply hWidth ([packet]++tail) hl s
      simpa only [output,List.append_assoc] using hs
    rw [hExpand (start+1) rounds (history++[packet]) live hLater]
    have hNext : next history = message := hMessage hg
    simp only [adaptivePath,hNext,packet,live]
  · rw [if_neg hg]
    apply Finset.sum_eq_zero
    intro p _
    obtain ⟨tail,hLen,hTr⟩ := adaptivePath_extends_history P next start (rounds+1) history p ψ
    have hReject : ¬ (output (adaptivePath P next start (rounds+1) p history ψ).1).isSome = true := by
      rw [hTr]
      exact fun h => hg (hScore tail hLen h)
    exact if_neg hReject

end QSampVerif.NativeFixedTranscript
