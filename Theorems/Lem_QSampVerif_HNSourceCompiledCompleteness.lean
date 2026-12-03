import Theorems.Lem_QSampVerif_HNSourcePhysicalScore
import Theorems.Lem_QSampVerif_HNHonestSourceScore
import Theorems.Lem_QSampVerif_HonestSourceEvalBounds
import Theorems.Lem_QSampVerif_VerifierFirstReport
import Theorems.Lem_QSampVerif_HNSourceScheduleSerialization

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open HonestSourceEval NativeEvalProgram NativeProgramEncoding
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- Public first-round sizes specialize the reusable compiler to the fixed
honest native source circuit. -/
def sourcePublic (packetSize data gates reports : ℕ) (hFit : 11 ≤ data) : PublicSource :=
  ⟨sourceCircuit, packetSize, data, gates, reports, hFit⟩

/-- Both physical reports, for a fixed key and ciphertext, compute the
original Eval CQ test with the exact contextual first decoder. -/
theorem sourcePhysicalPacket_eq {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ k, Fintype (M.tm.Γ k)]
    (packetSize data gates reports : ℕ) (hFit : 11 ≤ data)
    (S : QFHEScheme) (sk ek ct : Str) (t : Trial 9) (h : t.WithinFrame)
    (hPacket : (tup [ek, ct]).length ≤ packetSize)
    (hData : (S.eval ek sourceCircuit.code ct).N ≤ data)
    (hAux : 11 ≤ (S.eval ek sourceCircuit.code ct).N)
    (hGates : (S.eval ek sourceCircuit.code ct).circ.flatten.length ≤ gates)
    (hReports : (S.eval ek sourceCircuit.code ct).outW.length ≤ reports)
    (hRaw : f (compilerInput data gates reports sourceCircuit ek ct) =
      rawEvalProgram data gates reports (S.eval ek sourceCircuit.code ct) hData) :
    let A := M.toTM2ComputableAux
    let d := (sourcePublic packetSize data gates reports hFit).bounds M
    let hK : d.source.k = 11 := rfl
    let packet := tup [ek, ct]
    (∑ a : Qubits (attachedFirst A d questionCap).outW.length,
      ∑ b : Qubits (attachedSecond A d questionCap hK.ge).outW.length,
        if t.acceptsReport (sourceFirstDecoder sourceCircuit.code S sk
          (t.first.fixedCode (Question.frameWidth 9)) packet (List.ofFn a)) (List.ofFn b) then
          bornWeight (project (attachedSecond A d questionCap hK.ge).outW b
            (secondResponseState A d questionCap hK packet a t.second)) else 0) =
      evalTest S (S.eval ek sourceCircuit.code ct) 11 (sourceEPR 11) sk (sourceReferenceEffect t h) := by
  let A := M.toTM2ComputableAux
  let D := sourcePublic packetSize data gates reports hFit
  let d := D.bounds M
  let hK : d.source.k = 11 := rfl
  let packet := tup [ek, ct]
  let E := S.eval ek sourceCircuit.code ct
  let φ := liftRun E.circ (initEval E 11 (sourceEPR 11))
  let decode (a : Str) := S.dec sk (a.take E.outW.length)
  have hRuntime := D.compiler_fits M packet hPacket
  have hCompiled : f (d.headerCode ++ packet) = rawEvalProgram data gates reports E hData := hRaw
  obtain ⟨base, hFirst⟩ := firstStep_eval_factor M d packet hPacket hRuntime.1 hRuntime.2
    E hData hAux hGates hCompiled
  have hSecond := secondQuestion_fits t.second h.2
  let prob (a : Qubits (attachedFirst A d questionCap).outW.length) :=
    ∑ b : Qubits (attachedSecond A d questionCap hK.ge).outW.length,
      if t.acceptsReport (sourceFirstDecoder sourceCircuit.code S sk
        (t.first.fixedCode (Question.frameWidth 9)) packet (List.ofFn a)) (List.ofFn b) then
        bornWeight (project (attachedSecond A d questionCap hK.ge).outW b
          (secondResponseState A d questionCap hK packet a t.second)) else 0
  let test (a : Qubits reports) :=
    expR (paddedProject E hReports a φ) (sourceReferenceEffect t h (decode (List.ofFn a)))
  have hProb (a : Qubits (attachedFirst A d questionCap).outW.length) :
      prob a = test (firstReportEquiv A d questionCap a) := by
    have hCipher : sourceFirstDecoder sourceCircuit.code S sk (t.first.fixedCode (Question.frameWidth 9))
        packet (List.ofFn a) = decode (List.ofFn (firstReportEquiv A d questionCap a)) := by
      rw [sourceFirstDecoder, show packet = tup [ek, ct] from rfl, decodeFirstReply_tup, firstReportEquiv_list]
      rfl
    unfold prob test
    rw [hCipher]
    exact secondResponse_effect A d questionCap hK packet E hData hReports base φ hFirst a t.second
      hSecond.1 hSecond.2 (t.acceptsReport (decode (List.ofFn (firstReportEquiv A d questionCap a))))
  change ∑ a, prob a = _
  simp_rw [hProb]
  rw [(firstReportEquiv A d questionCap).sum_comp test]
  exact padded_evalTest S E hReports (sourceEPR 11) sk (sourceReferenceEffect t h)

theorem sourceEvalTest_undersized (S : QFHEScheme) (E : EvalCircuit) (sk : Str)
    (M : Str → Matrix (Qubits 11) (Qubits 11) ℂ) (h : E.N < 11) :
    evalTest S E 11 (sourceEPR 11) sk M = 0 := by
  have hz : initEval E 11 (sourceEPR 11) = 0 := by
    funext p
    exact dif_neg (Nat.not_le_of_lt h)
  unfold evalTest
  rw [hz]
  have hRun : liftRun E.circ (0 : JVec E.N 11) = 0 := by
    funext p
    exact congrFun (Steane.runLayered_zero E.circ) p.1
  simp [hRun, expR, jproject]


/-- The chosen register sizes cover every generated source packet and its
evaluation on the shared frame. -/
def SourcePacketsFit (S : QFHEScheme) (κ L packetSize data gates reports : ℕ) : Prop :=
  ∀ (x : Str), x.length = Question.frameWidth 9 →
    ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ x.length)),
      let key := S.gen κ L (List.ofFn g)
      let ct := S.enc κ key.1 x (List.ofFn e)
      let E := S.eval key.2 sourceCircuit.code ct
      (tup [key.2, ct]).length ≤ packetSize ∧ E.N ≤ data ∧
        E.circ.flatten.length ≤ gates ∧ E.outW.length ≤ reports

variable {S : QFHEScheme} {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

/-- The compiler may send the fixed empty program on an undersized evaluation.
The exact compilation specification is needed only on branches wide enough
to receive the source state. -/
def SourceCompilerCorrect (S : QFHEScheme) (f : Str → Str) : Prop :=
  ∀ (data gates reports : ℕ) (ek ct : Str),
    ((S.eval ek sourceCircuit.code ct).N ≥ 11) →
    (hData : (S.eval ek sourceCircuit.code ct).N ≤ data) →
    (S.eval ek sourceCircuit.code ct).circ.flatten.length ≤ gates →
    (S.eval ek sourceCircuit.code ct).outW.length ≤ reports →
    f (compilerInput data gates reports sourceCircuit ek ct) =
      rawEvalProgram data gates reports (S.eval ek sourceCircuit.code ct) hData

theorem sourceTrial_realTest_le (κ L packetSize data gates reports : ℕ) (hFit : 11 ≤ data)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports)
    (hCompiler : SourceCompilerCorrect S f) (t : Trial 9) (h : t.WithinFrame) :
    let A := M.toTM2ComputableAux
    let d := (sourcePublic packetSize data gates reports hFit).bounds M
    let x := t.first.fixedCode (Question.frameWidth 9)
    S.realTest κ L sourceCircuit x (sourceEPR sourceCircuit.k) (sourceReferenceEffect t h) ≤
      (t.questionSet (Question.frameWidth 9) (sourceFirstDecoder sourceCircuit.code)).testScore S κ L
        (attachedFirst A d questionCap) (attachedSecond A d questionCap (by change 11 ≤ 11; exact le_rfl))
        (zeroState (scheduleWidth A d questionCap)) := by
  let A := M.toTM2ComputableAux
  let d := (sourcePublic packetSize data gates reports hFit).bounds M
  let hK : d.source.k = 11 := rfl
  let x := t.first.fixedCode (Question.frameWidth 9)
  let decode := sourceFirstDecoder sourceCircuit.code
  let first := attachedFirst A d questionCap
  let second := attachedSecond A d questionCap hK.ge
  change S.realTest κ L sourceCircuit x (sourceEPR sourceCircuit.k) (sourceReferenceEffect t h) ≤
    (t.questionSet (Question.frameWidth 9) decode).testScore S κ L first second (zeroState _)
  rw [fixedTrial_score_expand t S κ L _ first second _ decode]
  unfold QFHEScheme.realTest fixedTrialBranchScore
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro g _
  dsimp only
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro e _
  let key := S.gen κ L (List.ofFn g)
  let ct := S.enc κ key.1 x (List.ofFn e)
  let E := S.eval key.2 sourceCircuit.code ct
  let msg := tup [key.2, ct]
  have hLen : x.length = Question.frameWidth 9 :=
    t.first.fixedCode_length _ (t.first.code_fits_of_jointSize h.1)
  obtain ⟨hP, hData, hG, hR⟩ := hPackets x hLen g e
  change evalTest S E 11 (sourceEPR 11) key.1 (sourceReferenceEffect t h) ≤
    ∑ a : Qubits first.outW.length, ∑ b : Qubits second.outW.length,
      if t.acceptsReport (decode S key.1 x msg (List.ofFn a)) (List.ofFn b) then
        bornWeight (project second.outW b (secondResponseState A d questionCap hK msg a t.second)) else 0
  by_cases hN : 11 ≤ E.N
  · have hRaw := hCompiler data gates reports key.2 ct hN hData hG hR
    exact (sourcePhysicalPacket_eq M packetSize data gates reports hFit S key.1 key.2 ct t h
      hP hData hN hG hR hRaw).symm.le
  · rw [sourceEvalTest_undersized S E key.1 (sourceReferenceEffect t h) (Nat.lt_of_not_ge hN)]
    apply Finset.sum_nonneg
    intro a _
    apply Finset.sum_nonneg
    intro b _
    split
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · exact le_rfl

/-- The actual bounded-bit Clifford test achieves the exact source
completeness value up to QFHE correctness and the fair-bit sampler error. -/
theorem honestSampledCliffordScore_ge (κ L bits packetSize data gates reports : ℕ) (hFit : 11 ≤ data)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports)
    (hCompiler : SourceCompilerCorrect S f) (σ ε : ℝ) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ) :
    let A := M.toTM2ComputableAux
    let d := (sourcePublic packetSize data gates reports hFit).bounds M
    (22 + Real.sqrt 2) / 24 - ε - ((2 : ℝ) ^ bits)⁻¹ ≤
      sampledCliffordScore S κ L (bits + 120) (attachedFirst A d questionCap)
        (attachedSecond A d questionCap (by change 11 ≤ 11; exact le_rfl)) (zeroState (scheduleWidth A d questionCap))
        (sourceFirstDecoder sourceCircuit.code) := by
  let A := M.toTM2ComputableAux
  let d := (sourcePublic packetSize data gates reports hFit).bounds M
  let ψ := zeroState (scheduleWidth A d questionCap)
  let decode := sourceFirstDecoder sourceCircuit.code
  let first := attachedFirst A d questionCap
  let second := attachedSecond A d questionCap (by change 11 ≤ 11; exact le_rfl)
  have hReal := (abs_le.mp (realSourceScore_mean_close S κ L σ ε hCorrect hDepth hSize)).1
  have hBound :
      (Fintype.card SourceTestCoins : ℝ)⁻¹ * (∑ c : SourceTestCoins,
        S.realTest κ L sourceCircuit ((sourceTrial c).first.fixedCode (Question.frameWidth 9))
          (sourceEPR sourceCircuit.k) (sourceReferenceEffect (sourceTrial c) (cliffordTrial_withinFrame c))) ≤
      idealCliffordScore S κ L (Question.frameWidth 9) first second ψ decode := by
    unfold idealCliffordScore
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
    exact Finset.sum_le_sum fun c _ => sourceTrial_realTest_le M κ L packetSize data gates reports hFit
      hPackets hCompiler (sourceTrial c) (cliffordTrial_withinFrame c)
  change (Fintype.card SourceTestCoins : ℝ)⁻¹ * (∑ c : SourceTestCoins,
    S.realTest κ L sourceCircuit ((sourceTrial c).first.fixedCode (Question.frameWidth 9))
      (sourceEPR 11) (sourceReferenceEffect (sourceTrial c) (cliffordTrial_withinFrame c))) ≤ _ at hBound
  have hSampler := (abs_le.mp (sampledCliffordScore_precision_error S κ L bits first second ψ decode)).1
  rw [show bornWeight ψ = 1 from bornWeight_zeroState _, mul_one] at hSampler
  change (22 + Real.sqrt 2) / 24 - ε - ((2 : ℝ) ^ bits)⁻¹ ≤
    sampledCliffordScore S κ L (bits + 120) first second ψ decode
  linarith

end

end QSampVerif.HNTest.NativeMeasurement
