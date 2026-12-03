import Theorems.Lem_QSampVerif_RSPTagTableAccept
import Theorems.Lem_QSampVerif_RSPCounterDecision

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The post-source test takes the final trusted counters, protected tag
table, and measured Bell word as input. -/
def rspLoggedTagInput (C₀ d K r : ℕ) [NeZero r] (log : RSPAttemptLog) (raw : Str) : Str :=
  tup [tup [unary C₀,unary K,unary d,unary log.retained.length,unary log.tests,unary log.wins],
    tup [unary r,rspTagPrivateTable r (rspTagPrivateLabel r log),raw]]

/-- The source score and tag replay require only the grouped records and
the actual Bell reply, so the program uses no challenge decryption. -/
theorem rspLoggedTagChecks_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d K r : ℕ) [NeZero r] (log : RSPAttemptLog) (raw : Str),
        f (rspLoggedTagInput C₀ d K r log raw) =
          unary (rspAttemptChecks C₀ d K log && rspTagReplyAccepted r log raw).toNat := by
  obtain ⟨score,hScore,hs⟩ := rspLoggedAttemptChecks_polytime
  obtain ⟨tags,hTags,ht⟩ := rspTagPrivateTableAccept_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨prod,hProd,hp⟩ := mul (argument (0 : Fin 2)) (argument 1)
  let args (w : Str) := tup [score (field 0 w),tags (field 1 w)]
  refine ⟨prod ∘ args,hProd.comp ((hScore.comp (hField 0)).tup2 (hTags.comp (hField 1))),?_⟩
  intro C₀ d K r hz log raw
  let w := rspLoggedTagInput C₀ d K r log raw
  let count := tup [unary C₀,unary K,unary d,unary log.retained.length,unary log.tests,unary log.wins]
  let table := tup [unary r,rspTagPrivateTable r (rspTagPrivateLabel r log),raw]
  have hCount : field 0 w = count := hF 0 ![count,table]
  have hTable : field 1 w = table := hF 1 ![count,table]
  have hTag := ht r (rspTagPrivateLabel r log) raw
  rw [← rspTagReplyAccepted_eq_tableDecision] at hTag
  change prod (args w) = _
  unfold args
  rw [hCount,hTable,show score count = _ from hs C₀ d K log,show tags table = _ from hTag]
  change prod (input (![(_ : ℕ),(_ : ℕ)] : Fin 2 → ℕ)) = _
  rw [hp]
  have hBool (a b : Bool) : a.toNat*b.toNat = (a && b).toNat := by cases a <;> cases b <;> rfl
  exact congrArg unary (hBool (rspAttemptChecks C₀ d K log) (rspTagReplyAccepted r log raw))

end QSampVerif.HNTest
