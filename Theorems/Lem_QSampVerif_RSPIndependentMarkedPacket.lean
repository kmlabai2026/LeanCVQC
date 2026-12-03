import Theorems.Lem_QSampVerif_RSPIndependentMarkedIndexed

set_option autoImplicit false
set_option maxRecDepth 6300
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

def independentMarkedFirstPacket {S : QFHEScheme} {κ L bits : ℕ} (A : RSPAttemptRequest)
    (reference : Question 9) (policy : SourceSubstitution SourceDefectFamily)
    (fresh : Fin 8 → Axis) (r : RSPAttemptCoins S κ L bits) : Str :=
  let keys := S.gen κ L (List.ofFn r.keygen)
  let q := (independentMarkedFirstQuestion A reference policy fresh).fixedCode (Question.frameWidth 9)
  tup [keys.2,S.enc κ keys.1 q (List.ofFn r.encrypt)]

theorem independentMarkedFirstPacket_real {S : QFHEScheme} {κ L bits : ℕ} (A : RSPAttemptRequest)
    (reference : Question 9) (fresh : Fin 8 → Axis) (r : RSPAttemptCoins S κ L bits) :
    independentMarkedFirstPacket A reference .real fresh r = rspAttemptFirstPacket A r := by
  simp only [independentMarkedFirstPacket,independentMarkedFirstQuestion_real,rspAttemptFirstPacket]

/-- The original generator and encryption coin fields encrypt the new
independent auxiliary plaintext. The diagnostic axes remain in the
private verifier record beside the secret key. -/
theorem independentMarkedIndexedPacket_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape : Str)
        (policy : SourceSubstitution SourceDefectFamily) (fresh : Qubits (tagSampleBits bits)),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let seed := rspAttemptCoinsAt S κ L bits i tape
        let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
        let a := sampleRSPTagAxes bits fresh
        let sk := (S.gen κ L (List.ofFn seed.keygen)).1
        f (independentMarkedIndexedInput C₀ d κ L bits i modes tape policy fresh) =
          tup [tup [sk,independentMarkedFirstPacket A reference policy a seed],
            A.secondMessage,independentMarkedDiagnosticAxes A policy a] := by
  obtain ⟨query, hQuery, hq⟩ := independentMarkedIndexedCodes_polytime hS reference
  obtain ⟨readCoins, hCoins, hc⟩ := rspIndexedCoinFields_polytime hS
  obtain ⟨encrypt, hEncrypt, he⟩ := rspEncryptedPacketWithKey_polytime hS
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨original, hOriginal, hOrig⟩ := tupField_polytime (0 : Fin 3)
  choose getHeader hHeader hH using (fun j : Fin 7 => tupField_polytime j)
  choose getCoin hGetCoin hCoin using (fun j : Fin 6 => tupField_polytime j)
  let row := field 0 ∘ original
  let header := field 0 ∘ row
  let headerArg (j : Fin 7) := getHeader j ∘ header
  let coin (j : Fin 6) := getCoin j ∘ readCoins ∘ row
  let plain := field 0 ∘ field 0 ∘ query
  let second := field 1 ∘ query
  let axes := field 1 ∘ field 0 ∘ query
  have hRow := (hField 0).comp hOriginal
  have hPublic (j : Fin 7) : PolyTimeComputable (headerArg j) := (hHeader j).comp ((hField 0).comp hRow)
  have hCoinField (j : Fin 6) : PolyTimeComputable (coin j) := (hGetCoin j).comp (hCoins.comp hRow)
  let args (w : Str) := tup [headerArg 3 w, headerArg 4 w, coin 4 w, plain w, coin 5 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [headerArg 3,headerArg 4,coin 4,plain,coin 5]
    intro f hf
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hPublic 3
    · exact hPublic 4
    · exact hCoinField 4
    · exact (hField 0).comp ((hField 0).comp hQuery)
    · exact hCoinField 5
  let result (w : Str) := tup [encrypt (args w),second w,axes w]
  have hResult : PolyTimeComputable result := by
    apply tuple_polytime [encrypt ∘ args,second,axes]
    intro f hf
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hEncrypt.comp hArgs
    · exact (hField 1).comp hQuery
    · exact (hField 1).comp ((hField 0).comp hQuery)
  refine ⟨result,hResult,?_⟩
  intro C₀ d κ L bits i modes tape policy fresh hC hd hK
  let seed := rspAttemptCoinsAt S κ L bits i tape
  let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
  let w := independentMarkedIndexedInput C₀ d κ L bits i modes tape policy fresh
  let input := rspIndexedRequestInput C₀ d κ L bits i modes tape
  let h := rspReplayHeader C₀ modes.length d κ L bits tape
  let record := tup [h,unary i]
  let a := sampleRSPTagAxes bits fresh
  let q := (independentMarkedFirstQuestion A reference policy a).fixedCode (Question.frameWidth 9)
  let s := A.secondMessage
  let z := independentMarkedDiagnosticAxes A policy a
  have hInp : original w = input := hOrig ![input,unary (markedPreparationChoice policy).val,List.ofFn fresh]
  have hRecord : row w = record := by
    change field 0 (original w) = _
    rw [hInp]
    exact hF 0 ![record,rspModeWord modes]
  have hHed : header w = h := by
    change field 0 (row w) = _
    rw [hRecord]
    exact hF 0 ![h,unary i]
  have hPublicEq (j : Fin 7) : headerArg j w =
      (![unary C₀,unary modes.length,unary d,unary κ,unary L,unary bits,tape] : Fin 7 → Str) j := by
    change getHeader j (header w) = _
    rw [hHed]
    exact hH j ![unary C₀,unary modes.length,unary d,unary κ,unary L,unary bits,tape]
  have hCoinEq (j : Fin 6) : coin j w = seed.fields j := by
    change getCoin j (readCoins (row w)) = _
    rw [hRecord,hc C₀ modes.length d κ L bits i tape,RSPAttemptCoins.encode_fields]
    exact hCoin j seed.fields
  have hCode : query w = tup [tup [q,z],s] := hq C₀ d κ L bits i modes tape policy fresh hC hd hK
  have hHead : field 0 (query w) = tup [q,z] := by
    rw [hCode]
    exact hF 0 ![tup [q,z],s]
  have hPlain : plain w = q := by
    change field 0 (field 0 (query w)) = _
    rw [hHead]
    exact hF 0 ![q,z]
  have hSecond : second w = s := by
    change field 1 (query w) = _
    rw [hCode]
    exact hF 1 ![tup [q,z],s]
  have hAxes : axes w = z := by
    change field 1 (field 0 (query w)) = _
    rw [hHead]
    exact hF 1 ![q,z]
  have hArgsEq : args w = tup [unary κ,unary L,List.ofFn seed.keygen,q,List.ofFn seed.encrypt] := by
    simp only [args,hPublicEq,hCoinEq,hPlain]
    rfl
  change tup [encrypt (args w),second w,axes w] = _
  rw [hArgsEq,hSecond,hAxes,he]
  rfl

end QSampVerif.HNTest
