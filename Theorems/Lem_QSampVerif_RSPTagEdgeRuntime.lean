import Theorems.Lem_QSampVerif_RSPTagLabelRuntime
import Theorems.Lem_QSampVerif_QFHEEncodingBounds

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms.Complexity HonestSourceEval

private def readTagAxis (w : Str) : Axis := ⟨w.length % 5, Nat.mod_lt _ (by decide)⟩

private theorem readTagAxis_unary (a : Axis) : readTagAxis (unary a.val) = a := by
  apply Fin.ext
  change (unary a.val).length % 5 = a.val
  simp only [unary, List.length_replicate, Nat.mod_eq_of_lt a.isLt]

private def readTagLabel (w : Str) : Axis × Bool :=
  (readTagAxis (packetEvaluationKey w), (packetCiphertext w).getD 0 false)

private theorem readTagLabel_code (label : Axis × Bool) : readTagLabel (rspTagLabelCode label) = label := by
  simp [readTagLabel, rspTagLabelCode, readTagAxis_unary]

private def edgeVote (w : Str) : Str :=
  let left := readTagLabel (packetEvaluationKey w)
  let right := readTagLabel (packetEvaluationKey (packetCiphertext w))
  let raw := packetCiphertext (packetCiphertext w)
  [rspTagEdgeAccepted left right (raw.getD 0 false) (raw.getD 1 false)]

/-- The private predicate for one actual tag edge, including the minus sign
for the YY eigenvalue, is a certified polynomial-time string program. -/
theorem rspTagEdgeAccepted_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (left right : Axis × Bool) (x z : Bool),
      f (tup [rspTagLabelCode left, tup [rspTagLabelCode right, [x,z]]]) =
        [rspTagEdgeAccepted left right x z] := by
  obtain ⟨f, hf, hs⟩ := FiniteStateReadout.bounded_polytime 90 edgeVote
  refine ⟨f, hf, ?_⟩
  intro a b x z
  have ha := a.1.isLt
  have hb := b.1.isLt
  have hl : (tup [rspTagLabelCode a, tup [rspTagLabelCode b, [x,z]]]).length ≤ 90 := by
    simp only [rspTagLabelCode, tup, List.flatMap_cons, List.flatMap_nil, List.length_append,
      selfDelim_length, List.length_cons, List.length_nil, unary, List.length_replicate]
    omega
  rw [hs _ hl]
  simp only [edgeVote, packetEvaluationKey_tup, packetCiphertext_tup, readTagLabel_code]
  rfl

end QSampVerif.HNTest
