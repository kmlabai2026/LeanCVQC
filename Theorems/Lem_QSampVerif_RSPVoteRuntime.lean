import Theorems.Lem_QSampVerif_RSPRequestRuntime

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- The evidence needed for one private test vote, including both original
raw transcript fields and the fixed evaluation circuit code. -/
def rspIndexedVoteInput (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode)
    (tape code : Str) (reply : Str × Str) : Str :=
  tup [rspIndexedRequestInput C₀ d κ L bits i modes tape, code, reply.1, reply.2]

/-- Reconstruct one indexed test vote using the original encrypted query,
first-reply decoder, and two raw transcript fields. Preparation returns no win. -/
private theorem rspIndexedDecodedAndWin_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape code : Str) (reply : Str × Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
        let r := rspAttemptCoinsAt S κ L bits i tape
        f (rspIndexedVoteInput C₀ d κ L bits i modes tape code reply) =
          tup [rspAttemptDecode (sourceFirstDecoder code) A r reply.1,
            [rspIndexedWin (sourceFirstDecoder code) C₀ d modes
              (fun j => rspAttemptCoinsAt S κ L bits j tape) (fun _ => reply) i]] := by
  obtain ⟨packet, hPacket, hp⟩ := rspIndexedRequestPacket_polytime hS
  obtain ⟨readCoins, hCoins, hc⟩ := rspIndexedCoinFields_polytime hS
  obtain ⟨branch, hBranch, hb⟩ := rspIndexedKeepBit_polytime hS
  obtain ⟨decode, hDecode, hd⟩ := decodeFirstReply_polytime hS
  obtain ⟨vote, hVote, hv⟩ := rspTestAcceptsReport_polytime
  choose get hGet hG using (fun j : Fin 4 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨getTest, hGetTest, ht⟩ := tupField_polytime (1 : Fin 6)
  let row := field 0 ∘ get 0
  let privatePacket := field 0 ∘ packet ∘ get 0
  let key := field 0 ∘ privatePacket
  let message := field 1 ∘ privatePacket
  let test := getTest ∘ readCoins ∘ row
  have hRow : PolyTimeComputable row := (hField 0).comp (hGet 0)
  have hPrivate : PolyTimeComputable privatePacket := (hField 0).comp (hPacket.comp (hGet 0))
  have hKey : PolyTimeComputable key := (hField 0).comp hPrivate
  have hMessage : PolyTimeComputable message := (hField 1).comp hPrivate
  have hTest : PolyTimeComputable test := hGetTest.comp (hCoins.comp hRow)
  let decodeArgs (w : Str) := tup [key w, get 1 w, message w, get 2 w]
  have hDecodeArgs : PolyTimeComputable decodeArgs := by
    apply tuple_polytime [key, get 1, message, get 2]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hKey
    · exact hGet 1
    · exact hMessage
    · exact hGet 2
  let decoded := decode ∘ decodeArgs
  let voteArgs (w : Str) := tup [test w, decoded w, get 3 w]
  have hVoteArgs : PolyTimeComputable voteArgs := by
    apply tuple_polytime [test, decoded, get 3]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hTest
    · exact hDecode.comp hDecodeArgs
    · exact hGet 3
  let checked := vote ∘ voteArgs
  let tally (w : Str) := [!w.getD 0 false && w.getD 1 false]
  obtain ⟨out, hOut, ho⟩ := FiniteStateReadout.bounded_polytime 2 tally
  refine ⟨fun w => tup [decoded w, out (branch (row w) ++ checked w)],
    (hDecode.comp hDecodeArgs).tup2 (hOut.comp ((hBranch.comp hRow).append (hVote.comp hVoteArgs))), ?_⟩
  intro C₀ d κ L bits i modes tape code reply hC hdPos hdK
  let r := rspAttemptCoinsAt S κ L bits i tape
  let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
  let v := rspIndexedRequestInput C₀ d κ L bits i modes tape
  let w := rspIndexedVoteInput C₀ d κ L bits i modes tape code reply
  let input : Fin 4 → Str := ![v, code, reply.1, reply.2]
  let rk := (S.gen κ L (List.ofFn r.keygen)).1
  let msg := rspAttemptFirstPacket A r
  let first := rspAttemptDecode (sourceFirstDecoder code) A r reply.1
  let keep := rspChoosePreparation C₀ modes.length d r.keep
  let won := (sourceTrial (sampleSourceCoins (bits+120) r.test)).acceptsReport first reply.2
  have hInput (j : Fin 4) : get j w = input j := hG j input
  have hRecord : row w = tup [rspReplayHeader C₀ modes.length d κ L bits tape, unary i] := by
    change field 0 (get 0 w) = _
    rw [hInput]
    exact hF 0 ![tup [rspReplayHeader C₀ modes.length d κ L bits tape, unary i], rspModeWord modes]
  have hKeep : branch (row w) = [keep] := by rw [hRecord]; exact hb _ _ _ _ _ _ _ _ hC hdPos hdK
  have hTestSpec : test w = List.ofFn r.test := by
    dsimp only [test, Function.comp_apply]
    rw [hRecord, hc, RSPAttemptCoins.encode_fields]
    change getTest (tup (List.ofFn r.fields)) = r.fields 1
    exact ht r.fields
  have hPacketSpec : privatePacket w = tup [rk, msg] := by
    dsimp only [privatePacket, Function.comp_apply]
    rw [hInput]
    change field 0 (packet v) = _
    rw [hp _ _ _ _ _ _ _ _ hC hdPos hdK]
    exact hF 0 ![tup [rk, msg], A.secondMessage]
  have hKeySpec : key w = rk := by
    change field 0 (privatePacket w) = _
    rw [hPacketSpec]
    exact hF 0 ![rk,msg]
  have hMsgSpec : message w = msg := by
    change field 1 (privatePacket w) = _
    rw [hPacketSpec]
    exact hF 1 ![rk,msg]
  have hDecodeSpec : decoded w = first := by
    dsimp only [decoded, Function.comp_apply, decodeArgs]
    rw [hKeySpec, hMsgSpec, hInput, hInput]
    let ek := (S.gen κ L (List.ofFn r.keygen)).2
    let ct := S.enc κ rk (A.first.fixedCode (Question.frameWidth 9)) (List.ofFn r.encrypt)
    change decode (tup [rk, code, tup [ek, ct], reply.1]) = _
    exact hd rk code ek ct reply.1
  have hChecked : checked w = [won] := by
    dsimp only [checked, Function.comp_apply, voteArgs]
    rw [hTestSpec, hDecodeSpec, hInput]
    exact hv (bits+120) r.test first reply.2
  change tup [decoded w, out (branch (row w) ++ checked w)] = _
  rw [hDecodeSpec]
  apply congrArg (fun result => tup [first, result])
  rw [hKeep, hChecked, ho _ (by simp)]
  change [!keep && won] = _
  have hVoteChoice : rspChoosePreparation C₀ modes.length d (rspAttemptCoinsAt S κ L bits i tape).keep = keep := rfl
  cases hBranch : keep
  · simp only [rspIndexedWin, rspIndexedRequest, rspAttemptRequestAtCount, hVoteChoice, hBranch,
      Bool.false_eq_true, if_false, Bool.not_false, Bool.true_and]
    change [won] = _
    unfold won first A rspIndexedRequest rspAttemptRequestAtCount
    rw [hVoteChoice, hBranch]
    rfl
  · simp only [rspIndexedWin, rspIndexedRequest, rspAttemptRequestAtCount, hVoteChoice, hBranch,
      if_true, Bool.not_true, Bool.false_and]

/-- The private decoded first reply on the same indexed row input. It is
also used to recover the retained tag labels. -/
theorem rspIndexedDecodedFirst_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape code : Str) (reply : Str × Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
        let r := rspAttemptCoinsAt S κ L bits i tape
        f (rspIndexedVoteInput C₀ d κ L bits i modes tape code reply) =
          rspAttemptDecode (sourceFirstDecoder code) A r reply.1 := by
  obtain ⟨both, hBoth, hSpec⟩ := rspIndexedDecodedAndWin_polytime hS
  obtain ⟨get, hGet, hg⟩ := tupField_polytime (0 : Fin 2)
  refine ⟨get ∘ both, hGet.comp hBoth, ?_⟩
  intro C₀ d κ L bits i modes tape code reply hc hd hdK
  change get (both (rspIndexedVoteInput C₀ d κ L bits i modes tape code reply)) = _
  rw [hSpec _ _ _ _ _ _ _ _ _ _ hc hd hdK]
  exact hg ![_,_]

theorem rspIndexedWin_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape code : Str) (reply : Str × Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        f (rspIndexedVoteInput C₀ d κ L bits i modes tape code reply) =
          [rspIndexedWin (sourceFirstDecoder code) C₀ d modes
            (fun j => rspAttemptCoinsAt S κ L bits j tape) (fun _ => reply) i] := by
  obtain ⟨both, hBoth, hSpec⟩ := rspIndexedDecodedAndWin_polytime hS
  obtain ⟨get, hGet, hg⟩ := tupField_polytime (1 : Fin 2)
  refine ⟨get ∘ both, hGet.comp hBoth, ?_⟩
  intro C₀ d κ L bits i modes tape code reply hc hd hdK
  change get (both (rspIndexedVoteInput C₀ d κ L bits i modes tape code reply)) = _
  rw [hSpec _ _ _ _ _ _ _ _ _ _ hc hd hdK]
  exact hg ![_,_]

end QSampVerif.HNTest
