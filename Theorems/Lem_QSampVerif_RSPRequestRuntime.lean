import Theorems.Lem_QSampVerif_RSPRequestCodes
import Theorems.Lem_QSampVerif_RSPKeepSchedule
import Theorems.Lem_QSampVerif_RSPEncryptedPacket

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- The input for one source request consists of its indexed tape record
and the verifier's ordered computation modes. -/
def rspIndexedRequestInput (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape : Str) : Str :=
  tup [tup [rspReplayHeader C₀ modes.length d κ L bits tape, unary i], rspModeWord modes]

/-- Index of the request sampler used at a literal attempt. -/
def rspIndexedCodeIndex {S : QFHEScheme} {κ L bits : ℕ} (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (i : ℕ) : Fin 9 :=
  let choose := rspIndexedChoice C₀ modes.length d coins
  let retained := (rspKeptIndices choose modes.length i).length
  rspRequestCodeIndex (choose i) (modes.getD retained .computational) (bitsEquivFin 2 (coins i).equatorial)

private theorem rspIndexedOrdinalAndCodes_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape : Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let coins := fun j => rspAttemptCoinsAt S κ L bits j tape
        let A := rspIndexedRequest C₀ d modes coins i
        f (rspIndexedRequestInput C₀ d κ L bits i modes tape) =
          tup [unary (rspIndexedCodeIndex C₀ d modes coins i).val,
            tup [A.first.fixedCode (Question.frameWidth 9), A.secondMessage]] := by
  obtain ⟨readCoins, hCoins, hc⟩ := rspIndexedCoinFields_polytime hS
  obtain ⟨choose, hChoose, hCh⟩ := rspIndexedKeepBit_polytime hS
  obtain ⟨count, hCount, hN⟩ := rspIndexedKeepCount_polytime hS
  obtain ⟨getMode, hGetMode, hm⟩ := rspModeAt_polytime
  obtain ⟨getEquator, hGetEquator, he⟩ := rspEquatorIndex_polytime
  obtain ⟨makeIndex, hMakeIndex, hi⟩ := rspRequestCodeIndex_program
  obtain ⟨questions, hQuestions, hq⟩ := rspAttemptQuestionCodes_polytime
  choose get hGet hG using (fun j : Fin 2 => tupField_polytime j)
  choose coinField hCoinField hF using (fun j : Fin 6 => tupField_polytime j)
  let boolUnary := StringTransducers.rewriteBits [] [] (fun b => if b then [true] else [])
  have hBoolUnary : PolyTimeComputable boolUnary := StringTransducers.rewriteBits_polytime ..
  let branch := boolUnary ∘ choose ∘ get 0
  let mode := getMode ∘ (fun w => tup [count (get 0 w), get 1 w])
  let coins (j : Fin 6) := coinField j ∘ readCoins ∘ get 0
  let equator := getEquator ∘ coins 3
  have hBranch : PolyTimeComputable branch := hBoolUnary.comp (hChoose.comp (hGet 0))
  have hMode : PolyTimeComputable mode := hGetMode.comp ((hCount.comp (hGet 0)).tup2 (hGet 1))
  have hField (j : Fin 6) : PolyTimeComputable (coins j) := (hCoinField j).comp (hCoins.comp (hGet 0))
  have hEquator : PolyTimeComputable equator := hGetEquator.comp (hField 3)
  let ordInput (w : Str) := tup [branch w, mode w, equator w]
  have hOrdInput : PolyTimeComputable ordInput := by
    apply tuple_polytime [branch, mode, equator]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hBranch
    · exact hMode
    · exact hEquator
  let ordinal := makeIndex ∘ ordInput
  let packed (w : Str) := tup [ordinal w, tup [coins 2 w, coins 1 w]]
  have hPacked : PolyTimeComputable packed := (hMakeIndex.comp hOrdInput).tup2 ((hField 2).tup2 (hField 1))
  refine ⟨fun w => tup [ordinal w, questions (packed w)], (hMakeIndex.comp hOrdInput).tup2 (hQuestions.comp hPacked), ?_⟩
  intro C₀ d κ L bits i modes tape hC hd hdK
  let r := rspAttemptCoinsAt S κ L bits i tape
  let K := modes.length
  let record := tup [rspReplayHeader C₀ K d κ L bits tape, unary i]
  let w := rspIndexedRequestInput C₀ d κ L bits i modes tape
  let branchBit := rspChoosePreparation C₀ K d r.keep
  let retained := (rspKeptIndices (rspIndexedChoice C₀ K d (fun j => rspAttemptCoinsAt S κ L bits j tape)) K i).length
  let nextMode := modes.getD retained .computational
  let equatorial := bitsEquivFin 2 r.equatorial
  have h₀ : get 0 w = record := hG 0 ![record, rspModeWord modes]
  have h₁ : get 1 w = rspModeWord modes := hG 1 ![record, rspModeWord modes]
  have hCoinFieldSpec (j : Fin 6) : coins j w = r.fields j := by
    dsimp only [coins, Function.comp_apply]
    rw [h₀, hc, RSPAttemptCoins.encode_fields]
    exact hF j r.fields
  have hBranchSpec : branch w = unary branchBit.toNat := by
    dsimp only [branch, Function.comp_apply]
    rw [h₀, hCh C₀ K d κ L bits i tape hC hd hdK]
    change boolUnary [branchBit] = _
    cases branchBit <;> rfl
  have hModeSpec : mode w = unary nextMode.codeBit.toNat := by
    change getMode (tup [count (get 0 w), get 1 w]) = _
    rw [h₀, h₁, hN C₀ K d κ L bits i tape hC hd hdK]
    exact hm modes retained
  have hEquatorSpec : equator w = unary equatorial.val := by
    change getEquator (coins 3 w) = _
    rw [hCoinFieldSpec]
    exact he r.equatorial
  have hOrdinalSpec : ordinal w = unary (rspRequestCodeIndex branchBit nextMode equatorial).val := by
    dsimp only [ordinal, ordInput, Function.comp_apply]
    rw [hBranchSpec, hModeSpec, hEquatorSpec, rspRequestCodeIndex_value]
    exact hi ![branchBit.toNat, nextMode.codeBit.toNat, equatorial.val]
  change tup [ordinal w, questions (packed w)] = _
  rw [hOrdinalSpec]
  apply congrArg (fun output => tup [unary (rspRequestCodeIndex branchBit nextMode equatorial).val, output])
  simp only [packed, hOrdinalSpec, hCoinFieldSpec]
  exact hq C₀ d modes retained r

theorem rspIndexedCodeIndex_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape : Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        f (rspIndexedRequestInput C₀ d κ L bits i modes tape) =
          unary (rspIndexedCodeIndex C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i).val := by
  obtain ⟨both, hBoth, hSpec⟩ := rspIndexedOrdinalAndCodes_polytime hS
  obtain ⟨get, hGet, hg⟩ := tupField_polytime (0 : Fin 2)
  refine ⟨get ∘ both, hGet.comp hBoth, ?_⟩
  intro C₀ d κ L bits i modes tape hc hd hdK
  change get (both (rspIndexedRequestInput C₀ d κ L bits i modes tape)) = _
  rw [hSpec _ _ _ _ _ _ _ _ hc hd hdK]
  exact hg ![_,_]

/-- Emit the original plaintext and second-round questions directly from
one indexed tape record and the verifier's computation modes. -/
theorem rspIndexedRequestCodes_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape : Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
        f (rspIndexedRequestInput C₀ d κ L bits i modes tape) =
          tup [A.first.fixedCode (Question.frameWidth 9), A.secondMessage] := by
  obtain ⟨both, hBoth, hSpec⟩ := rspIndexedOrdinalAndCodes_polytime hS
  obtain ⟨get, hGet, hg⟩ := tupField_polytime (1 : Fin 2)
  refine ⟨get ∘ both, hGet.comp hBoth, ?_⟩
  intro C₀ d κ L bits i modes tape hc hd hdK
  change get (both (rspIndexedRequestInput C₀ d κ L bits i modes tape)) = _
  rw [hSpec _ _ _ _ _ _ _ _ hc hd hdK]
  exact hg ![_,_]

/-- Compute the literal encrypted first packet, the corresponding secret
key, and the literal second question using the same indexed tape fields. -/
theorem rspIndexedRequestPacket_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape : Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
        let r := rspAttemptCoinsAt S κ L bits i tape
        let sk := (S.gen κ L (List.ofFn r.keygen)).1
        f (rspIndexedRequestInput C₀ d κ L bits i modes tape) =
          tup [tup [sk, rspAttemptFirstPacket A r], A.secondMessage] := by
  obtain ⟨query, hQuery, hq⟩ := rspIndexedRequestCodes_polytime hS
  obtain ⟨readCoins, hCoins, hc⟩ := rspIndexedCoinFields_polytime hS
  obtain ⟨encrypt, hEncrypt, he⟩ := rspEncryptedPacketWithKey_polytime hS
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  choose headerField hHeaderField hH using (fun j : Fin 7 => tupField_polytime j)
  choose coinField hCoinField hC using (fun j : Fin 6 => tupField_polytime j)
  let header := field 0 ∘ field 0
  let getPublic (j : Fin 7) := headerField j ∘ header
  let getCoin (j : Fin 6) := coinField j ∘ readCoins ∘ field 0
  let plain := field 0 ∘ query
  let second := field 1 ∘ query
  have hPublic (j : Fin 7) : PolyTimeComputable (getPublic j) :=
    (hHeaderField j).comp ((hField 0).comp (hField 0))
  have hCoin (j : Fin 6) : PolyTimeComputable (getCoin j) := (hCoinField j).comp (hCoins.comp (hField 0))
  have hPlain : PolyTimeComputable plain := (hField 0).comp hQuery
  have hSecond : PolyTimeComputable second := (hField 1).comp hQuery
  let args (w : Str) := tup [getPublic 3 w, getPublic 4 w, getCoin 4 w, plain w, getCoin 5 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [getPublic 3, getPublic 4, getCoin 4, plain, getCoin 5]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hPublic 3
    · exact hPublic 4
    · exact hCoin 4
    · exact hPlain
    · exact hCoin 5
  refine ⟨fun w => tup [encrypt (args w), second w], (hEncrypt.comp hArgs).tup2 hSecond, ?_⟩
  intro C₀ d κ L bits i modes tape hPos hd hdK
  let r := rspAttemptCoinsAt S κ L bits i tape
  let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
  let w := rspIndexedRequestInput C₀ d κ L bits i modes tape
  let h := rspReplayHeader C₀ modes.length d κ L bits tape
  let row := tup [h, unary i]
  let q := A.first.fixedCode (Question.frameWidth 9)
  let s := A.secondMessage
  have hRow : field 0 w = row := hF 0 ![row, rspModeWord modes]
  have hHeader : header w = h := by
    change field 0 (field 0 w) = _
    rw [hRow]
    exact hF 0 ![h, unary i]
  have hRead (j : Fin 7) : getPublic j w =
      (![unary C₀, unary modes.length, unary d, unary κ, unary L, unary bits, tape] : Fin 7 → Str) j := by
    dsimp only [getPublic, Function.comp_apply]
    rw [hHeader]
    exact hH j ![unary C₀, unary modes.length, unary d, unary κ, unary L, unary bits, tape]
  have hSeed (j : Fin 6) : getCoin j w = r.fields j := by
    dsimp only [getCoin, Function.comp_apply]
    rw [hRow, hc, RSPAttemptCoins.encode_fields]
    exact hC j r.fields
  have hQ : query w = tup [q, s] := hq C₀ d κ L bits i modes tape hPos hd hdK
  have hPlainSpec : plain w = q := by
    dsimp only [plain, Function.comp_apply]
    rw [hQ]
    exact hF 0 ![q,s]
  have hSecondSpec : second w = s := by
    dsimp only [second, Function.comp_apply]
    rw [hQ]
    exact hF 1 ![q,s]
  have hParams : args w = tup [unary κ, unary L, List.ofFn r.keygen, q, List.ofFn r.encrypt] := by
    simp only [args, hRead, hSeed, hPlainSpec]
    rfl
  change tup [encrypt (args w), second w] = _
  rw [hParams, hSecondSpec, he]
  rfl

end QSampVerif.HNTest
