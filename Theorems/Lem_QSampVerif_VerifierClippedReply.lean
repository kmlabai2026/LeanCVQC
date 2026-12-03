import Theorems.Lem_QSampVerif_VerifierPrefixView
import Theorems.Lem_QSampVerif_UnaryTupleLookup

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private def clippedFields (V : ClassicalVerifier) (x : Str) (tr : List (Str × Str)) : List Str :=
  tr.flatMap fun p => [p.1.take (V.msgBound x),p.2.take (V.msgBound x)]

private theorem clippedFields_length (V : ClassicalVerifier) (x : Str) (tr : List (Str × Str)) :
    (clippedFields V x tr).length = 2*tr.length := by
  induction tr with
  | nil => simp [clippedFields]
  | cons p ps ih =>
    change ([p.1.take (V.msgBound x),p.2.take (V.msgBound x)] ++ clippedFields V x ps).length = _
    rw [List.length_append,ih]
    simp [Nat.mul_succ,Nat.add_comm]

private theorem clippedFields_reply (V : ClassicalVerifier) (x : Str) (tr : List (Str × Str))
    (r : ℕ) (h : r < tr.length) :
    (clippedFields V x tr)[2*r+1]'(by rw [clippedFields_length]; omega) = tr[r].2.take (V.msgBound x) := by
  induction tr generalizing r with
  | nil => simp at h
  | cons p ps ih =>
    cases r with
    | zero => rfl
    | succ r =>
      have hr : r < ps.length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using h
      change ([p.1.take (V.msgBound x),p.2.take (V.msgBound x)] ++ clippedFields V x ps)[2*(r+1)+1]'(by
        rw [List.length_append,clippedFields_length]
        simp only [List.length_cons,List.length_nil]
        omega) =
        ps[r].2.take (V.msgBound x)
      rw [List.getElem_append_right (by simp; omega)]
      have he : 2*(r+1)+1-2 = 2*r+1 := by omega
      have h₁ : 2*(r+1)+1-2 < (clippedFields V x ps).length := by rw [clippedFields_length]; omega
      have h₂ : 2*r+1 < (clippedFields V x ps).length := by rw [clippedFields_length]; omega
      have hGet : (clippedFields V x ps)[2*(r+1)+1-2]'h₁ = (clippedFields V x ps)[2*r+1]'h₂ := by
        apply Option.some.inj
        rw [← List.getElem?_eq_getElem h₁,← List.getElem?_eq_getElem h₂,he]
      exact hGet.trans (ih r hr)

/-- The suffix verifier reads the prover's actual message at a specified
round, with exactly the clipping applied by the original verifier view. -/
theorem verifierClippedReply_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (r : Fin tr.length),
      f (tup [V.view x tape tr,unary r.val]) = tr[r].2.take (V.msgBound x) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨index,hIndex,hi⟩ := add (mul (constant 2) (argument (0 : Fin 1))) (constant 1)
  obtain ⟨fields,hFields,hf⟩ := tupField_polytime (2 : Fin 3)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let position (w : Str) := index (selfDelim (pair 1 w))
  have hPosition : PolyTimeComputable position := hIndex.comp (StringTransducers.selfDelim_polytime.comp (hPair 1))
  refine ⟨fun w => lookup (tup [position w,fields (pair 0 w)]),
    hLookup.comp (hPosition.tup2 (hFields.comp (hPair 0))),?_⟩
  intro V x tape tr r
  let view := V.view x tape tr
  let w := tup [view,unary r.val]
  have h0 : pair 0 w = view := hP 0 ![view,unary r.val]
  have h1 : pair 1 w = unary r.val := hP 1 ![view,unary r.val]
  have hTable : fields view = tup (clippedFields V x tr) := hf ![x,tape,tup (clippedFields V x tr)]
  have hPos : position w = unary (2*r.val+1) := by
    change index (selfDelim (pair 1 w)) = _
    rw [h1]
    have hEnc : input (![r.val] : Fin 1 → ℕ) = selfDelim (unary r.val) := by simp [input,tup]
    rw [← hEnc]
    exact hi ![r.val]
  change lookup (tup [position w,fields (pair 0 w)]) = _
  rw [hPos,h0,hTable,hl _ _ (by rw [clippedFields_length]; have := r.isLt; omega)]
  exact clippedFields_reply V x tr r.val r.isLt

end QSampVerif
