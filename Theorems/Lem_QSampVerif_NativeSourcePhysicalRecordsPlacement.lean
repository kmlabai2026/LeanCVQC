import Theorems.Lem_QSampVerif_NativeSourceOriginalBranchPlacement
import Theorems.Lem_QSampVerif_NativeSourceWindowLog

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix

set_option backward.isDefEq.respectTransparency false in
/-- Enlarging the live reference preserves the private decryption and
verdict and the physical ciphertext, and it keeps both raw words in
their original order. -/
theorem nativeUnretainedPublicRecord_place {n m : ℕ} (e : Fin n ↪ Fin m) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (decode : RSPFirstDecoder) (A : RSPAttemptRequest)
    (r : NativeUnretainedAttemptRecord S κ L first next) :
    nativeUnretainedPublicRecord S κ L (placeSourceRound e first) (placeSourceRound e next) decode A
      (placeFirstRecord e S κ L (Question.frameWidth 9) first r.1,placedFirstReplyEquiv next.outW e r.2) =
      nativeUnretainedPublicRecord S κ L first next decode A r := by
  have hWord : List.ofFn (placeFirstRecord e S κ L (Question.frameWidth 9) first r.1).2.2 = List.ofFn r.1.2.2 :=
    placedFirstReplyEquiv_word first.outW e r.1.2.2
  have hLabel := decodedLabel_placeFirstRecord e S κ L (Question.frameWidth 9) first r.1
    (A.first.fixedCode (Question.frameWidth 9)) decode
  change compiledCHSHFirstLabel S κ L (Question.frameWidth 9)
      (placeFirstRecord e S κ L (Question.frameWidth 9) first r.1)
      (A.first.fixedCode (Question.frameWidth 9)) decode =
    compiledCHSHFirstLabel S κ L (Question.frameWidth 9) r.1 (A.first.fixedCode (Question.frameWidth 9)) decode at hLabel
  unfold nativeUnretainedPublicRecord nativeSourceOriginalPacket
  dsimp only
  rw [hWord,placedFirstReplyEquiv_word next.outW e r.2]
  cases A with
  | test trial => rw [hLabel]; rfl
  | prepare axes => rfl

/-- The literal source path's first encrypted response and second
challenge response keep the exact original amplitudes, on any
initialized placement of the original live prover register. -/
theorem nativeUnretainedAttempt_on_liveCore {S : QFHEScheme} {κ L bits : ℕ} (P : Prover) (k i : ℕ)
    (A : RSPAttemptRequest) (seed : RSPAttemptCoins S κ L bits) (ψ : QState P.n)
    (a : Outcome P.steps[2*i]?) (b : Outcome P.steps[2*i+1]?) :
    let first := markedOriginalStep P (2*i)
    let next := markedOriginalStep P (2*i+1)
    let e := nativeSourceLiveCore P.n k
    let r := placeFirstRecord e S κ L (Question.frameWidth 9) first
      (seed.keygen,seed.encrypt,originalStepOutcomeEquiv P (2*i) a)
    let raw := placedFirstReplyEquiv next.outW e (originalStepOutcomeEquiv P (2*i+1) b)
    (nativeUnretainedAttempt S κ L (placeSourceRound e first) (placeSourceRound e next) A).op (r,raw) *ᵥ
      Steane.onRegister e ψ =
      Steane.onRegister e (response P.steps[2*i+1]? A.secondMessage
        (sourceCipherAmplitude S κ L (2*i) • response P.steps[2*i]? (rspAttemptFirstPacket A seed) ψ a) b) := by
  intro first next e r raw
  rw [nativeUnretainedAttempt_mulVec]
  have hPlaced := placedCompiledTwoReplyState_onRegister e S κ L (Question.frameWidth 9) first next
    (A.first.fixedCode (Question.frameWidth 9)) A.secondMessage ψ
    (seed.keygen,seed.encrypt,originalStepOutcomeEquiv P (2*i) a)
    (originalStepOutcomeEquiv P (2*i+1) b)
  refine hPlaced.trans ?_
  rw [originalStepOutcomeEquiv_response,compiledOriginalSourceFirstReply]

set_option backward.isDefEq.respectTransparency false in
/-- Real retained labels and their public packets are unchanged by
the placement of the original prover into the retained coordinate frame. -/
theorem nativeRetainedPublicRecord_place {n m : ℕ} (e : Fin n ↪ Fin m) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (r : SourceRecord S κ L first) (a : Qubits next.outW.length) :
    let q := preparationQuestion 9 axes
    let first' := placeSourceRound e first
    let r' := placeFirstRecord e S κ L (Question.frameWidth 9) first r
    let a' := placedFirstReplyEquiv next.outW e a
    let packet := nativeSourceOriginalPacket S κ L first q r
    let packet' := nativeSourceOriginalPacket S κ L first' q r'
    (packet'.1,tup [packet'.2,List.ofFn a'],preparationBits (oldSourceLabel S κ L first' axes decode r')) =
      (packet.1,tup [packet.2,List.ofFn a],preparationBits (oldSourceLabel S κ L first axes decode r)) := by
  intro q first' r' a' packet packet'
  have hRaw : List.ofFn r'.2.2 = List.ofFn r.2.2 :=
    placedFirstReplyEquiv_word first.outW e r.2.2
  have hSecond : List.ofFn a' = List.ofFn a := placedFirstReplyEquiv_word next.outW e a
  have hLabel : oldSourceLabel S κ L first' axes decode r' = oldSourceLabel S κ L first axes decode r :=
    decodedLabel_placeFirstRecord e S κ L (Question.frameWidth 9) first r
      (q.fixedCode (Question.frameWidth 9)) decode
  rw [hSecond,hLabel]
  unfold packet' packet nativeSourceOriginalPacket
  dsimp only
  rw [hRaw]
  rfl

end QSampVerif.HNTest.NativeLabel
