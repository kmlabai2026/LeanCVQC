import Theorems.Lem_QSampVerif_RSPVoteRuntime
import Theorems.Lem_QSampVerif_RSPAttemptReplies

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- A shared source context followed by the clipped, original verifier view. -/
def rspVerifierCounterInput (C₀ d κ L bits n : ℕ) (modes : List RSPComputationMode)
    (tape code view : Str) : Str :=
  tup [tup [rspReplayHeader C₀ modes.length d κ L bits tape, rspModeWord modes, code, view], unary n]

/-- Count true outputs from a uniform indexed row program. -/
theorem countIndexedBits_polytime {f : Str → Str} (hf : PolyTimeComputable f) :
    ∃ count : Str → Str, PolyTimeComputable count ∧
      ∀ (header : Str) (n : ℕ) (p : ℕ → Bool),
        (∀ i < n, f (tup [header, unary i]) = [p i]) →
        count (tup [header, unary n]) = unary ((List.range n).filter p).length := by
  obtain ⟨run, hRun, hr⟩ := NativeTemplateStream.indexedRows_polytime hf
  let tally := StringTransducers.rewriteBits [] [] (fun b => if b then [true] else [])
  have hTally : PolyTimeComputable tally := StringTransducers.rewriteBits_polytime ..
  have hCount (xs : List ℕ) (p : ℕ → Bool) :
      tally (xs.flatMap fun i => [p i]) = unary (xs.filter p).length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases h : p x <;> simp_all [tally, StringTransducers.rewriteBits, unary, List.replicate_succ]
  refine ⟨tally ∘ run, hTally.comp hRun, ?_⟩
  intro header n p hp
  have hRows : run (tup [header, unary n]) = (List.range n).flatMap (fun i => [p i]) := by
    rw [hr]
    exact List.flatMap_congr (fun i hi => hp i (List.mem_range.mp hi))
  change tally (run (tup [header, unary n])) = _
  rw [hRows, hCount]

/-- All three counters read the original view. Every tested row reconstructs
its own encrypted request and then applies the exact reply predicate. -/
theorem rspVerifierCounters_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (input : Str) (tr : List (Str × Str))
        (C₀ d κ L bits n : ℕ) (modes : List RSPComputationMode) (tape code : Str),
        n ≤ tr.length / 2 → 1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let raw := tr.map fun p => p.2.take (V.msgBound input)
        let log := rspIndexedLog (sourceFirstDecoder code) C₀ d modes
          (fun i => rspAttemptCoinsAt S κ L bits i tape)
          (fun i => (rspCompletedReplies raw).getD i ([], [])) n
        f (rspVerifierCounterInput C₀ d κ L bits n modes tape code (V.view input tape tr)) =
          tup [unary log.retained.length, unary log.tests, unary log.wins] := by
  obtain ⟨keep, hKeep, hk⟩ := rspIndexedKeepBit_polytime hS
  obtain ⟨countKeep, hCountKeep, hkc⟩ := rspIndexedKeepCount_polytime hS
  obtain ⟨vote, hVote, hv⟩ := rspIndexedWin_polytime hS
  obtain ⟨readReply, hReply, hr⟩ := rspVerifierAttemptReplies_polytime
  choose outer hOuter hO using (fun j : Fin 2 => tupField_polytime j)
  choose inner hInner hI using (fun j : Fin 4 => tupField_polytime j)
  let header := outer 0
  let index := outer 1
  let context (j : Fin 4) := inner j ∘ header
  have hContext (j : Fin 4) : PolyTimeComputable (context j) := (hInner j).comp (hOuter 0)
  let row (w : Str) := tup [context 0 w, index w]
  have hRow : PolyTimeComputable row := (hContext 0).tup2 (hOuter 1)
  let neg := StringTransducers.rewriteBits [] [] (fun b => [!b])
  have hNeg : PolyTimeComputable neg := StringTransducers.rewriteBits_polytime ..
  let tested := neg ∘ keep ∘ row
  have hTested : PolyTimeComputable tested := hNeg.comp (hKeep.comp hRow)
  let request (w : Str) := tup [row w, context 1 w]
  let reply := readReply ∘ (fun w => tup [index w, context 3 w])
  have hRequest : PolyTimeComputable request := hRow.tup2 (hContext 1)
  have hRead : PolyTimeComputable reply := hReply.comp ((hOuter 1).tup2 (hContext 3))
  let response (j : Fin 2) := outer j ∘ reply
  have hResponse (j : Fin 2) : PolyTimeComputable (response j) := (hOuter j).comp hRead
  let voteInput (w : Str) := tup [request w, context 2 w, response 0 w, response 1 w]
  have hVoteInput : PolyTimeComputable voteInput := by
    apply tuple_polytime [request, context 2, response 0, response 1]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hRequest
    · exact hContext 2
    · exact hResponse 0
    · exact hResponse 1
  let won := vote ∘ voteInput
  obtain ⟨ct, hCT, hct⟩ := countIndexedBits_polytime hTested
  obtain ⟨cw, hCW, hcw⟩ := countIndexedBits_polytime (hVote.comp hVoteInput)
  let retained := countKeep ∘ row
  have hRetained : PolyTimeComputable retained := hCountKeep.comp hRow
  refine ⟨fun w => tup [retained w, ct w, cw w], tuple_polytime [retained, ct, cw] ?_, ?_⟩
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hRetained
    · exact hCT
    · exact hCW
  · intro V input tr C₀ d κ L bits n modes tape code hN hC hd hdK
    let K := modes.length
    let H := rspReplayHeader C₀ K d κ L bits tape
    let view := V.view input tape tr
    let headerInput : Fin 4 → Str := ![H, rspModeWord modes, code, view]
    let headerWord := tup (List.ofFn headerInput)
    let word (i : ℕ) := tup [headerWord, unary i]
    let raw := tr.map fun p => p.2.take (V.msgBound input)
    let responses (i : ℕ) := (rspCompletedReplies raw).getD i ([], [])
    let coins (i : ℕ) := rspAttemptCoinsAt S κ L bits i tape
    let isKeep := rspIndexedChoice C₀ K d coins
    let isWin := rspIndexedWin (sourceFirstDecoder code) C₀ d modes coins responses
    have hIndex (i : ℕ) : index (word i) = unary i := hO 1 ![headerWord, unary i]
    have hContextSpec (i : ℕ) (j : Fin 4) : context j (word i) = headerInput j := by
      change inner j (header (word i)) = _
      rw [show header (word i) = headerWord from hO 0 ![headerWord, unary i]]
      exact hI j headerInput
    have hRowSpec (i : ℕ) : row (word i) = tup [H, unary i] := by
      simp only [row, hContextSpec, hIndex]
      rfl
    have hKeepCount : retained (word n) = unary (rspKeptIndices isKeep K n).length := by
      change countKeep (row (word n)) = _
      rw [hRowSpec]
      exact hkc C₀ K d κ L bits n tape hC hd hdK
    have hTestRow (i : ℕ) : tested (word i) = [!(isKeep i)] := by
      change neg (keep (row (word i))) = _
      rw [hRowSpec, hk C₀ K d κ L bits i tape hC hd hdK]
      rfl
    have hReplySpec (i : ℕ) (hi : i < n) : reply (word i) = tup [(responses i).1, (responses i).2] := by
      change readReply (tup [index (word i), context 3 (word i)]) = _
      simp only [hIndex, hContextSpec]
      exact hr V input tape tr i (by omega)
    have hWinRow (i : ℕ) (hi : i < n) : won (word i) = [isWin i] := by
      have hResponseSpec (j : Fin 2) : response j (word i) = (![ (responses i).1, (responses i).2] : Fin 2 → Str) j := by
        change outer j (reply (word i)) = _
        rw [hReplySpec i hi]
        exact hO j ![(responses i).1, (responses i).2]
      have hInput : voteInput (word i) = rspIndexedVoteInput C₀ d κ L bits i modes tape code (responses i) := by
        simp only [voteInput, request, hRowSpec, hContextSpec, hResponseSpec]
        rfl
      change vote (voteInput (word i)) = _
      rw [hInput, hv C₀ d κ L bits i modes tape code (responses i) hC hd hdK]
      unfold isWin rspIndexedWin
      cases rspIndexedRequest C₀ d modes coins i <;> rfl
    have hTestCount := hct headerWord n (fun i => !(isKeep i)) (fun i _ => hTestRow i)
    have hWinCount := hcw headerWord n isWin hWinRow
    change tup [retained (word n), ct (word n), cw (word n)] = _
    rw [hKeepCount, hTestCount, hWinCount]
    simp only [rspIndexedLog, List.length_reverse, List.length_map]
    rfl

end QSampVerif.HNTest
