import Theorems.Lem_QSampVerif_NativeAdaptiveCounterfactual

set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- A fixed accepted original history can be computed with another
command function if both callbacks agree on every accepted prefix.
The rejected histories give zero on both sides. -/
theorem adaptivePath_accepted_eq_of_prefixCommand {M : Type*} [Zero M] (P : Prover)
    (left right : Transcript → Str) (i k : ℕ) (a : Path P i k) (past : Transcript)
    (ψ : QState P.n) (accept : Transcript → Prop) (value : Transcript × QState P.n → M) :
    let l := adaptivePath P left i k a past ψ
    let r := adaptivePath P right i k a past ψ
    (accept l.1 → ∀ j < k, left (l.1.take (past.length+j)) = right (l.1.take (past.length+j))) →
    (accept r.1 → ∀ j < k, left (r.1.take (past.length+j)) = right (r.1.take (past.length+j))) →
    (if accept l.1 then value l else 0) = if accept r.1 then value r else 0 := by
  intro l r hL hR
  have hHist (next : Transcript → Str) :
      (adaptivePath P next i k a past ψ).1 = past ++ (adaptiveRecords P next i k a past).map Prod.snd :=
    congrArg Prod.fst (adaptivePath_eq_replay P next i k a past ψ)
  by_cases hl : accept l.1
  · have hEq : l = r := adaptivePath_eq_of_prefixCommand P left right i k a past ψ (by
      intro j hj
      rw [← hHist left]
      exact hL hl j hj)
    rw [hEq]
  · by_cases hr : accept r.1
    · have hEq : r = l := adaptivePath_eq_of_prefixCommand P right left i k a past ψ (by
        intro j hj
        rw [← hHist right]
        exact (hR hr j hj).symm)
      rw [hEq]
    · rw [if_neg hl,if_neg hr]

end QSampVerif.NativeFixedTranscript
