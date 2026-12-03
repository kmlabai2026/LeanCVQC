import Theorems.Lem_QSampVerif_VerifierTranscript
import Theorems.Lem_QSampVerif_UnaryTupleLookup
import Theorems.Lem_QSampVerif_NativeTemplateStream

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Dispatch a verifier message at a public stage boundary. Both stages
read the original private view with the same message clipping. -/
theorem verifierStageNext_polytime {first later sizeWord : Str → Str} (hFirst : PolyTimeComputable first)
    (hLater : PolyTimeComputable later) (hSize : PolyTimeComputable sizeWord) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (n : ℕ),
        sizeWord x = unary n →
        f (V.view x tape tr) = if tr.length < n then first (V.view x tape tr) else later (V.view x tape tr) := by
  obtain ⟨round,hRound,hr⟩ := verifierTranscriptLength_polytime
  obtain ⟨common,hCommon,hc⟩ := tupField_polytime (0 : Fin 3)
  obtain ⟨branch,hBranch,hb⟩ := ifLt (argument (0 : Fin 2)) (argument 1) (constant 0) (constant 1)
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  let index (w : Str) := branch (tup [round w,sizeWord (common w)])
  have hIndex : PolyTimeComputable index := hBranch.comp (hRound.tup2 (hSize.comp hCommon))
  refine ⟨fun w => lookup (tup [index w,tup [first w,later w]]),hLookup.comp (hIndex.tup2 (hFirst.tup2 hLater)),?_⟩
  intro V x tape tr n hSizeEq
  let w := V.view x tape tr
  let flat := tup (tr.flatMap fun p => [p.1.take (V.msgBound x),p.2.take (V.msgBound x)])
  have hx : common w = x := hc ![x,tape,flat]
  have hIndexEq : index w = unary (if tr.length < n then 0 else 1) := by
    change branch (tup [round w,sizeWord (common w)]) = _
    rw [hx,hSizeEq,show round w = unary tr.length from hr V x tape tr]
    exact hb ![tr.length,n]
  change lookup (tup [index w,tup [first w,later w]]) = _
  rw [hIndexEq]
  split
  · exact hl [first w,later w] 0 (by change 0 < 2; decide)
  · exact hl [first w,later w] 1 (by change 1 < 2; decide)

end QSampVerif
