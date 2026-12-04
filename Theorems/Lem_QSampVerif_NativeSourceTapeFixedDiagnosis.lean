import Theorems.Lem_QSampVerif_NativeSourceTapeVote
import Theorems.Lem_QSampVerif_RSPMarkedDefectPayload
import Theorems.Lem_QSampVerif_RSPAttemptCoinSplit

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 8100

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open Turing UnaryTupleArithmetic NativeTapeTemplate HonestSourceEval NativeFixedTranscript
open scoped Classical

/-- Fix the nonchallenged packet and actual chosen inner axes outside
the experiment. The bounded decoder reads only its own coherent raw
first reply, keeping the original verifier code and reply convention. -/
def nativeSourceFixedDiagnosisTemplate {tape : ℕ} (axes : SourceAxisRequest) (secret code packet : Str)
    (raw : Template tape) : Template tape :=
  tuple [literal (markedDefectAxesCode axes),literal secret,literal code,literal packet,raw]

/-- One native machine computes the exact diagnosis payload for every
fixed independent nonchallenged setting. Its last nine output ports
also serve as the original real retained label. -/
theorem nativeSourceFixedDiagnosisTemplate_machine {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id f,
      ∀ {tape κ L bits : ℕ} (axes : SourceAxisRequest) (coins : RSPAttemptCoins S κ L bits)
        (code : Str) (raw : Template tape) (a : Qubits tape),
        let secret := (S.gen κ L (List.ofFn coins.keygen)).1
        let packet := rspAttemptFirstPacket (.prepare axes) coins
        let w := nativeSourceFixedDiagnosisTemplate axes secret code packet raw
        f (instantiate a w) =
          markedDefectPayload (axes,markedDefectLabels
            (rspAttemptDecode (sourceFirstDecoder code) (.prepare axes) coins (instantiate a raw))) := by
  obtain ⟨decode,hDecode,hDecodeOut⟩ := decodeFirstReply_polytime hS
  choose get hGet hField using (fun j : Fin 5 => tupField_polytime j)
  let args (w : Str) := tup [get 1 w,get 2 w,get 3 w,get 4 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [get 1,get 2,get 3,get 4]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> exact hGet _
  let f (w : Str) := get 0 w ++ markedDefectLabelCode (decode (args w))
  obtain ⟨M⟩ := (hGet 0).append (markedDefectLabelCode_polytime.comp (hDecode.comp hArgs))
  refine ⟨f,M,?_⟩
  intro tape κ L bits axes coins code raw a secret packet w
  let fields : Fin 5 → Str := ![markedDefectAxesCode axes,secret,code,packet,instantiate a raw]
  have hInput (j : Fin 5) : get j (instantiate a w) = fields j := by
    simp only [w,nativeSourceFixedDiagnosisTemplate,instantiate_tuple,List.map_cons,List.map_nil,instantiate_literal]
    exact hField j fields
  have hOut : decode (args (instantiate a w)) =
      rspAttemptDecode (sourceFirstDecoder code) (.prepare axes) coins (instantiate a raw) := by
    simp only [args,hInput]
    let ek := (S.gen κ L (List.ofFn coins.keygen)).2
    let ct := S.enc κ secret ((preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)) (List.ofFn coins.encrypt)
    change decode (tup [secret,code,tup [ek,ct],instantiate a raw]) = _
    exact hDecodeOut secret code ek ct (instantiate a raw)
  simp only [f,hInput,hOut,markedDefectPayload,markedDefectLabelCode]
  rfl

/-- The fixed formatter's left and right input pieces name exactly the
same decoded record used by the original retained matrix branch. -/
theorem nativeSourceFixedDiagnosis_labels {n κ L bits : ℕ} {S : QFHEScheme}
    (first : RoundStep n) (axes : SourceAxisRequest) (coins : RSPAttemptCoins S κ L bits)
    (code : Str) (r : Qubits first.outW.length) :
    markedDefectLabels (rspAttemptDecode (sourceFirstDecoder code) (.prepare axes) coins (List.ofFn r)) =
      preparationBits (oldSourceLabel S κ L first axes (sourceFirstDecoder code) (coins.keygen,coins.encrypt,r)) := by
  rw [rspAttemptDecode_eq_original (sourceFirstDecoder code) (.prepare axes) coins r]
  rfl

end QSampVerif.HNTest.NativeLabel
