import Theorems.Lem_QSampVerif_RSPCounterRuntime
import Theorems.Lem_QSampVerif_RSPTagMessageRuntime
import Theorems.Lem_QSampVerif_UnaryTupleLookup

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval

/-- A row program for the private data of one retained attempt. -/
def RSPRetainedRowProgram (S : QFHEScheme) (serialize : RSPRetainedPreparation → Str) : Prop :=
  ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape code : Str) (reply : Str × Str),
      1 ≤ C₀ → 0 < d → d ≤ modes.length →
      let coins := fun j => rspAttemptCoinsAt S κ L bits j tape
      rspIndexedChoice C₀ modes.length d coins i = true →
      let record := rspIndexedRetained (sourceFirstDecoder code) C₀ d modes coins (fun _ => reply) i
      f (rspIndexedVoteInput C₀ d κ L bits i modes tape code reply) = serialize record

/-- Read the chronological retained records from the literal verifier view.
The row program sees the original key, query and clipped replies for its
selected attempt, each recovered from the same view and private tape. -/
theorem rspVerifierRetainedRows_polytime {S : QFHEScheme} (hS : S.Efficient)
    (serialize : RSPRetainedPreparation → Str) (hRow : RSPRetainedRowProgram S serialize) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (input : Str) (tr : List (Str × Str))
        (C₀ d κ L bits : ℕ) (modes : List RSPComputationMode) (tape code : Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let raw := tr.map fun p => p.2.take (V.msgBound input)
        let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) tape raw
        modes.length ≤ log.retained.length →
        f (rspVerifierCounterInput C₀ d κ L bits (tr.length/2) modes tape code (V.view input tape tr)) =
          tup (log.retained.reverse.map serialize) := by
  obtain ⟨keepIds, hKeepIds, hi⟩ := rspVerifierKeptIndicesWord_polytime hS
  obtain ⟨find, hFind, hf⟩ := unaryTupleLookup_polytime
  obtain ⟨reply, hReply, hr⟩ := rspVerifierAttemptReplies_polytime
  obtain ⟨body, hBody, hBodySpec⟩ := hRow
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  choose inner hInner hI using (fun j : Fin 4 => tupField_polytime j)
  obtain ⟨getK, hGetK, hg⟩ := tupField_polytime (1 : Fin 7)
  let original := field 0
  let context (j : Fin 4) := inner j ∘ field 0 ∘ original
  let attempts := field 1 ∘ original
  have hContext (j : Fin 4) : PolyTimeComputable (context j) := (hInner j).comp ((hField 0).comp (hField 0))
  let ids := keepIds ∘ (fun w => tup [context 0 w, attempts w])
  have hIDs : PolyTimeComputable ids := hKeepIds.comp ((hContext 0).tup2 ((hField 1).comp (hField 0)))
  let chosen := find ∘ (fun w => tup [field 1 w, ids w])
  have hChosen : PolyTimeComputable chosen := hFind.comp ((hField 1).tup2 hIDs)
  let viewPair := reply ∘ (fun w => tup [chosen w, context 3 w])
  have hViewPair : PolyTimeComputable viewPair := hReply.comp (hChosen.tup2 (hContext 3))
  let coordinate (j : Fin 2) := field j ∘ viewPair
  let request (w : Str) := tup [tup [context 0 w, chosen w], context 1 w]
  have hRequest : PolyTimeComputable request := ((hContext 0).tup2 hChosen).tup2 (hContext 1)
  let args (w : Str) := tup [request w, context 2 w, coordinate 0 w, coordinate 1 w]
  have hArgs : PolyTimeComputable args := by
    apply UnaryTupleArithmetic.tuple_polytime [request, context 2, coordinate 0, coordinate 1]
    intro f h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact hRequest
    · exact hContext 2
    · exact (hField 0).comp hViewPair
    · exact (hField 1).comp hViewPair
  let one := selfDelim ∘ body ∘ args
  have hOne : PolyTimeComputable one := StringTransducers.selfDelim_polytime.comp (hBody.comp hArgs)
  obtain ⟨run, hRun, hs⟩ := NativeTemplateStream.indexedRows_polytime hOne
  let keptCount := getK ∘ inner 0 ∘ field 0
  have hKeptCount : PolyTimeComputable keptCount := hGetK.comp ((hInner 0).comp (hField 0))
  have hId : PolyTimeComputable (id : Str → Str) := by
    have heq : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits]
    rw [← heq]
    exact StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => run (tup [w, keptCount w]), hRun.comp (hId.tup2 hKeptCount), ?_⟩
  intro V input tr C₀ d κ L bits modes tape code hC hd hdK raw log hAdequate
  let K := modes.length
  let n := tr.length / 2
  let H := rspReplayHeader C₀ K d κ L bits tape
  let view := V.view input tape tr
  let head := tup [H, rspModeWord modes, code, view]
  let w := rspVerifierCounterInput C₀ d κ L bits n modes tape code view
  let coins (j : ℕ) := rspAttemptCoinsAt S κ L bits j tape
  let choose := rspIndexedChoice C₀ K d coins
  let kept := rspKeptIndices choose K n
  let responses (j : ℕ) := (rspCompletedReplies raw).getD j ([], [])
  let records := rspIndexedRetained (sourceFirstDecoder code) C₀ d modes coins responses
  have hRaw : raw.length / 2 = n := by simp [raw, n]
  have hLog : log = rspIndexedLog (sourceFirstDecoder code) C₀ d modes coins responses n := by
    unfold log
    rw [rspVerifierPrefixLog_eq_indexed, hRaw]
  have hRetained : log.retained.reverse = kept.map records := by
    rw [hLog]
    exact List.reverse_reverse _
  have hKeepSize : K ≤ kept.length := by simpa only [← List.length_map records, ← hRetained, List.length_reverse] using hAdequate
  have hExact : kept.length = K := le_antisymm (by rw [rspKeptIndices_count]; exact Nat.min_le_left _ _) hKeepSize
  have hHead : field 0 w = head := hF 0 ![head, unary n]
  have hKeptCountEq : keptCount w = unary K := by
    dsimp only [keptCount, Function.comp_apply]
    rw [hHead, show inner 0 head = H from hI 0 ![H,rspModeWord modes,code,view]]
    exact hg ![unary C₀,unary K,unary d,unary κ,unary L,unary bits,tape]
  let expected (v : Fin K) := serialize (records (kept[v.val]'(v.isLt.trans_le hKeepSize)))
  have hActual (v : Fin K) : one (tup [w, unary v.val]) = selfDelim (expected v) := by
    let u := tup [w, unary v.val]
    let i := kept[v.val]'(v.isLt.trans_le hKeepSize)
    have hOriginal : original u = w := hF 0 ![w, unary v.val]
    have hAttempt : attempts u = unary n := by
      change field 1 (original u) = _
      rw [hOriginal]
      exact hF 1 ![head,unary n]
    have hCtx (j : Fin 4) : context j u = (![H,rspModeWord modes,code,view] : Fin 4 → Str) j := by
      change inner j (field 0 (original u)) = _
      rw [hOriginal, hHead]
      exact hI j ![H,rspModeWord modes,code,view]
    have hIds : ids u = tup (kept.map unary) := by
      dsimp only [ids, Function.comp_apply]
      rw [hCtx, hAttempt]
      exact hi C₀ K d κ L bits n tape hC hd hdK
    have hChosenEq : chosen u = unary i := by
      dsimp only [chosen, Function.comp_apply]
      rw [show field 1 u = unary v.val from hF 1 ![w,unary v.val], hIds]
      have hv : v.val < (kept.map unary).length := by simp only [List.length_map]; exact v.isLt.trans_le hKeepSize
      rw [hf (kept.map unary) v.val hv, List.getElem_map]
    have hI : i ∈ (List.range n).filter choose := List.mem_of_mem_take (List.getElem_mem _)
    obtain ⟨hin, hSelect⟩ := List.mem_filter.mp hI
    have hBound := List.mem_range.mp hin
    have hRawPair : viewPair u = tup [(responses i).1,(responses i).2] := by
      dsimp only [viewPair, Function.comp_apply]
      rw [hChosenEq, hCtx]
      exact hr V input tape tr i (by omega)
    have hCoord (j : Fin 2) : coordinate j u = (![(responses i).1,(responses i).2] : Fin 2 → Str) j := by
      dsimp only [coordinate, Function.comp_apply]
      rw [hRawPair]
      exact hF j ![(responses i).1,(responses i).2]
    have hArgsEq : args u = rspIndexedVoteInput C₀ d κ L bits i modes tape code (responses i) := by
      simp only [args, request, hCtx, hChosenEq, hCoord]
      rfl
    dsimp only [one, Function.comp_apply]
    rw [hArgsEq, hBodySpec C₀ d κ L bits i modes tape code (responses i) hC hd hdK hSelect]
    rfl
  have hExpected : List.ofFn expected = log.retained.reverse.map serialize := by
    rw [hRetained, List.map_map]
    apply List.ext_getElem
    · simp only [List.length_ofFn,List.length_map,hExact]
    · intro j hj hj'
      rw [List.getElem_ofFn, List.getElem_map]
      rfl
  change run (tup [w, keptCount w]) = _
  rw [hKeptCountEq, hs, ← hExpected]
  have hrange : List.range K = List.ofFn (fun j : Fin K => j.val) := by
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      rw [List.getElem_range, List.getElem_ofFn]
  simp only [hrange,tup,List.flatMap_def,List.map_ofFn]
  exact congrArg List.flatten (congrArg List.ofFn (funext hActual))

end QSampVerif.HNTest
