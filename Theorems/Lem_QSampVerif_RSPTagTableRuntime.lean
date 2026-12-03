import Theorems.Lem_QSampVerif_RSPTagTablePredicate
import Theorems.Lem_QSampVerif_RSPCounterRuntime
import Theorems.Lem_QSampVerif_RSPTagMessageRuntime

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval NativeMeasurement

/-- Reconstruct the private full tag table directly from the original
clipped view and the tape-selected attempts, in chronological vertex order. -/
theorem rspVerifierTagTable_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (input : Str) (tr : List (Str × Str))
        (C₀ d κ L bits r : ℕ) [NeZero r] (modes : List RSPComputationMode) (tape code : Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length → modes.length = r*r →
        let raw := tr.map fun p => p.2.take (V.msgBound input)
        let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) tape raw
        r*r ≤ log.retained.length →
        f (rspVerifierCounterInput C₀ d κ L bits (tr.length/2) modes tape code (V.view input tape tr)) =
          rspTagPrivateTable r (rspTagPrivateLabel r log) := by
  obtain ⟨keepIds, hKeepIds, hi⟩ := rspVerifierKeptIndicesWord_polytime hS
  obtain ⟨find, hFind, hf⟩ := unaryTupleLookup_polytime
  obtain ⟨reply, hReply, hr⟩ := rspVerifierAttemptReplies_polytime
  obtain ⟨tagBank, hTagBank, htb⟩ := rspIndexedTagBank_polytime hS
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
  let one := selfDelim ∘ tagBank ∘ args
  have hOne : PolyTimeComputable one := StringTransducers.selfDelim_polytime.comp (hTagBank.comp hArgs)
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
  intro V input tr C₀ d κ L bits r hz modes tape code hC hd hdK hK raw log hAdequate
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
  have hKeepSize : r*r ≤ kept.length := by simpa only [← List.length_map records, ← hRetained, List.length_reverse] using hAdequate
  have hHead : field 0 w = head := hF 0 ![head, unary n]
  have hKeptCountEq : keptCount w = unary K := by
    dsimp only [keptCount, Function.comp_apply]
    rw [hHead, show inner 0 head = H from hI 0 ![H,rspModeWord modes,code,view]]
    exact hg ![unary C₀,unary K,unary d,unary κ,unary L,unary bits,tape]
  let ports (v : Fin (r*r)) : Fin 8 → Str := fun j =>
    rspTagLabelCode (rspTagPrivateLabel r log ((rspTagVertexOrder r).symm v,j))
  let expected (v : Fin (r*r)) := tup ([] :: List.ofFn (ports v))
  have hActual (v : Fin (r*r)) : one (tup [w, unary v.val]) = selfDelim (expected v) := by
    let u := tup [w, unary v.val]
    let i := kept[v.val]'(v.isLt.trans_le hKeepSize)
    let vertex := (rspTagVertexOrder r).symm v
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
    have hPort (j : Fin 8) : rspTagPrivateLabel r log (vertex,j) =
        ((records i).axes j.succ, (records i).label j.succ) := by
      unfold rspTagPrivateLabel
      rw [← rspTagVertexOrder_index r vertex, show rspTagVertexOrder r vertex = v from Equiv.apply_symm_apply _ _]
      dsimp only
      have hIndex : v.val < log.retained.reverse.length := by
        rw [List.length_reverse]
        exact v.isLt.trans_le hAdequate
      rw [List.getElem?_eq_getElem hIndex]
      have hRecord : log.retained.reverse[v.val] = records i := by
        have hm : v.val < (kept.map records).length := by simp only [List.length_map]; exact v.isLt.trans_le hKeepSize
        have he := congrArg (fun x : List RSPRetainedPreparation => x[v.val]?) hRetained
        rw [List.getElem?_eq_getElem hIndex, List.getElem?_eq_getElem hm, List.getElem_map] at he
        exact Option.some.inj he
      rw [hRecord]
    dsimp only [one, Function.comp_apply]
    rw [hArgsEq, htb C₀ d κ L bits i modes tape code (responses i) hC hd hdK hSelect]
    apply congrArg selfDelim
    change tup ([] :: List.ofFn (fun j : Fin 8 => rspTagLabelCode ((records i).axes j.succ, (records i).label j.succ))) =
      tup ([] :: List.ofFn (ports v))
    apply congrArg (fun a : Fin 8 → Str => tup ([] :: List.ofFn a))
    funext j
    exact congrArg rspTagLabelCode (hPort j).symm
  change run (tup [w, keptCount w]) = _
  rw [hKeptCountEq, hs, show K = r*r from hK]
  change (List.range (r*r)).flatMap (fun j => one (tup [w, unary j])) = tup (List.ofFn expected)
  have hrange : List.range (r*r) = List.ofFn (fun j : Fin (r*r) => j.val) := by
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      rw [List.getElem_range, List.getElem_ofFn]
  simp only [hrange, tup, List.flatMap_def, List.map_ofFn]
  exact congrArg List.flatten (congrArg List.ofFn (funext hActual))

end QSampVerif.HNTest
