import Theorems.Lem_QSampVerif_NativeSourceCoreChronology
import Theorems.Lem_QSampVerif_NativeSourceOriginalBranchPlacement
import Theorems.Lem_QSampVerif_RSPAttemptCoinSplit

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

/-- The literal original pair of raw replies at this attempt. -/
abbrev NativeSourceAttemptRaw (P : Prover) (i : ℕ) :=
  Outcome P.steps[2*i]? × Outcome P.steps[2*i+1]?

private def nativeSourceAttemptChoiceEquiv (P : Prover) (i : ℕ) (S : QFHEScheme) (κ L : ℕ) :
    (RSPAttemptCipherCoins S κ L × NativeSourceAttemptRaw P i) ≃
      NativeUnretainedAttemptRecord S κ L (markedOriginalStep P (2*i)) (markedOriginalStep P (2*i+1)) where
  toFun v := ((v.1.1,v.1.2,originalStepOutcomeEquiv P (2*i) v.2.1),originalStepOutcomeEquiv P (2*i+1) v.2.2)
  invFun r := ((r.1.1,r.1.2.1),((originalStepOutcomeEquiv P (2*i)).symm r.1.2.2,(originalStepOutcomeEquiv P (2*i+1)).symm r.2))
  left_inv := by rintro ⟨⟨g,c⟩,⟨a,b⟩⟩; simp
  right_inv := by rintro ⟨⟨g,c,a⟩,b⟩; simp

/-- The literal two-round response on the original verifier tape,
including its opaque sent packet and the grouped verdict or label. -/
noncomputable def nativeSourceLiteralAttempt {S : QFHEScheme} {κ L bits : ℕ}
    (P : Prover) (i : ℕ) (kept : Bool) (request : RSPAttemptRequest) (decode : RSPFirstDecoder)
    (seed : RSPAttemptCoins S κ L bits) (raw : NativeSourceAttemptRaw P i)
    (p : List NativeSourcePublicRecord × QState P.n) : List NativeSourcePublicRecord × QState P.n :=
  let A := if kept then RSPAttemptRequest.prepare (sourceRequestAxes request) else request
  let sent := rspAttemptFirstPacket A seed
  let a := reply P.steps[2*i]? raw.1
  let b := reply P.steps[2*i+1]? raw.2
  let decoded := rspAttemptDecode decode A seed a
  let label : Qubits 9 := match A with
    | .test trial => fun j => decide (j.val=0) && trial.acceptsReport decoded b
    | .prepare _ => if kept then preparationBits decoded else fun _ => false
  let φ := sourceCipherAmplitude S κ L (2*i) • response P.steps[2*i]? sent p.2 raw.1
  let ψ := response P.steps[2*i+1]? A.secondMessage φ raw.2
  (p.1 ++ [(sent,tup [a,b],label)],ψ)

/-- The pure real core call sums exactly the original cryptographic seed
choices and both actual native raw replies, including omitted rounds. -/
theorem nativeSourceCoreTaggedStep_literal (P : Prover) (S : QFHEScheme) (κ L bits i : ℕ) (kept : Bool)
    (decode : RSPFirstDecoder) (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (setup : RSPAttemptSetupCoins bits) (p : List NativeSourcePublicRecord × QState P.n) :
    nativeSourceCoreTaggedStep P S κ L decode request (i,kept) (Finsupp.single p 1) =
      ∑ z : RSPAttemptCipherCoins S κ L × NativeSourceAttemptRaw P i,
        Finsupp.single (nativeSourceLiteralAttempt P i kept (request i p.1) decode
          (rspAttemptCoinsFromSections setup z.1) z.2 p) 1 := by
  let first := markedOriginalStep P (2*i)
  let next := markedOriginalStep P (2*i+1)
  let E := nativeSourceAttemptChoiceEquiv P i S κ L
  cases kept with
  | false =>
    let A := request i p.1
    let q := A.first.fixedCode (Question.frameWidth 9)
    let branch (r : NativeUnretainedAttemptRecord S κ L first next) : NativeSourceKetHistory P.n 0 :=
      Finsupp.single (p.1 ++ [nativeUnretainedPublicRecord S κ L first next decode A r],
        response (some next) A.secondMessage
          (compiledCHSHFirstState S κ L (Question.frameWidth 9) first q p.2 r.1)
          (show Outcome (some next) from r.2)) 1
    simp only [nativeSourceCoreTaggedStep,Bool.false_eq_true,if_false,nativeUnretainedKetStep,
      Finsupp.linearCombination_single,one_smul]
    change (∑ r, branch r) = _
    rw [← E.sum_comp branch]
    apply Finset.sum_congr rfl
    intro z _
    let seed := rspAttemptCoinsFromSections setup z.1
    have hFirst : compiledCHSHFirstState S κ L (Question.frameWidth 9) first q p.2
        (z.1.1,z.1.2,originalStepOutcomeEquiv P (2*i) z.2.1) =
        sourceCipherAmplitude S κ L (2*i) • response P.steps[2*i]? (rspAttemptFirstPacket A seed) p.2 z.2.1 :=
      compiledOriginalSourceFirstReply P i A seed z.2.1 p.2
    have hSecond (φ : QState P.n) : response (some next) A.secondMessage φ
        (show Outcome (some next) from originalStepOutcomeEquiv P (2*i+1) z.2.2) =
      response P.steps[2*i+1]? A.secondMessage φ z.2.2 :=
      originalStepOutcomeEquiv_response P (2*i+1) A.secondMessage z.2.2 φ
    have hWord₁ := originalStepOutcomeEquiv_word P (2*i) z.2.1
    have hWord₂ := originalStepOutcomeEquiv_word P (2*i+1) z.2.2
    have hLabel : compiledCHSHFirstLabel S κ L (Question.frameWidth 9)
        (z.1.1,z.1.2,originalStepOutcomeEquiv P (2*i) z.2.1) (A.first.fixedCode (Question.frameWidth 9)) decode =
      rspAttemptDecode decode A seed (List.ofFn (originalStepOutcomeEquiv P (2*i) z.2.1)) :=
      (rspAttemptDecode_eq_original decode A seed (originalStepOutcomeEquiv P (2*i) z.2.1)).symm
    unfold branch nativeSourceLiteralAttempt nativeUnretainedPublicRecord nativeSourceOriginalPacket
    dsimp only [E,nativeSourceAttemptChoiceEquiv,Equiv.coe_fn_mk]
    rw [hFirst,hSecond,hLabel,hWord₁,hWord₂]
    cases h : request i p.1 <;> simp [A,h,rspAttemptFirstPacket,rspAttemptCoinsFromSections,seed]
  | true =>
    let axes := sourceRequestAxes (request i p.1)
    let A := RSPAttemptRequest.prepare axes
    let q := preparationQuestion 9 axes
    let branch (z : NativeUnretainedAttemptRecord S κ L first next) : NativeSourceKetHistory P.n 0 :=
      let packet := nativeSourceOriginalPacket S κ L first q z.1
      Finsupp.single
        (p.1 ++ [(packet.1,tup [packet.2,List.ofFn z.2],preparationBits (oldSourceLabel S κ L first axes decode z.1))],
          response (some next) [] (compiledCHSHFirstState S κ L (Question.frameWidth 9) first
            (q.fixedCode (Question.frameWidth 9)) p.2 z.1) (show Outcome (some next) from z.2)) 1
    simp only [nativeSourceCoreTaggedStep,if_true,nativeSourceCoreRetainedStep,Finsupp.linearCombination_single,one_smul]
    change (∑ r, ∑ a, branch (r,a)) = _
    rw [← Fintype.sum_prod_type,← E.sum_comp branch]
    apply Finset.sum_congr rfl
    intro z _
    let seed := rspAttemptCoinsFromSections setup z.1
    have hFirst : compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9)) p.2
        (z.1.1,z.1.2,originalStepOutcomeEquiv P (2*i) z.2.1) =
        sourceCipherAmplitude S κ L (2*i) • response P.steps[2*i]? (rspAttemptFirstPacket A seed) p.2 z.2.1 :=
      compiledOriginalSourceFirstReply P i A seed z.2.1 p.2
    have hSecond (φ : QState P.n) : response (some next) [] φ
        (show Outcome (some next) from originalStepOutcomeEquiv P (2*i+1) z.2.2) =
      response P.steps[2*i+1]? [] φ z.2.2 :=
      originalStepOutcomeEquiv_response P (2*i+1) [] z.2.2 φ
    have hWord₁ := originalStepOutcomeEquiv_word P (2*i) z.2.1
    have hWord₂ := originalStepOutcomeEquiv_word P (2*i+1) z.2.2
    have hLabel : compiledCHSHFirstLabel S κ L (Question.frameWidth 9)
        (z.1.1,z.1.2,originalStepOutcomeEquiv P (2*i) z.2.1) (A.first.fixedCode (Question.frameWidth 9)) decode =
      rspAttemptDecode decode A seed (List.ofFn (originalStepOutcomeEquiv P (2*i) z.2.1)) :=
      (rspAttemptDecode_eq_original decode A seed (originalStepOutcomeEquiv P (2*i) z.2.1)).symm
    have hLabel' : decodedLabel S κ L (Question.frameWidth 9)
        (z.1.1,z.1.2,originalStepOutcomeEquiv P (2*i) z.2.1) (q.fixedCode (Question.frameWidth 9)) decode =
      rspAttemptDecode decode A seed (List.ofFn (originalStepOutcomeEquiv P (2*i) z.2.1)) := hLabel
    unfold branch nativeSourceLiteralAttempt nativeSourceOriginalPacket oldSourceLabel
    dsimp only [E,nativeSourceAttemptChoiceEquiv,Equiv.coe_fn_mk]
    rw [hFirst,hSecond,hLabel',hWord₁,hWord₂]
    rfl

end QSampVerif.HNTest.NativeLabel
