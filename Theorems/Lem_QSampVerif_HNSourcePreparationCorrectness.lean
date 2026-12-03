import Theorems.Lem_QSampVerif_HNSourcePreparationEffects
import Theorems.Lem_QSampVerif_QFHEEvaluationWidth

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open HonestSourceEval
open scoped Classical Matrix ComplexOrder

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

private def sourceCoinMean {g e : ℕ} (F : Qubits g → Qubits e → ℝ) : ℝ :=
  ((2 : ℝ) ^ g)⁻¹ * ∑ a, ((2 : ℝ) ^ e)⁻¹ * ∑ b, F a b

private theorem sourceCoinMean_mono {g e : ℕ} {F G : Qubits g → Qubits e → ℝ} (h : ∀ a b, F a b ≤ G a b) :
    sourceCoinMean F ≤ sourceCoinMean G := by
  unfold sourceCoinMean
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => h a b) (by positivity)

private theorem sourceCoinMean_sub {g e : ℕ} (F G : Qubits g → Qubits e → ℝ) :
    sourceCoinMean F - sourceCoinMean G = sourceCoinMean (fun a b => F a b - G a b) := by
  simp [sourceCoinMean, Finset.sum_sub_distrib, mul_sub]

private theorem sourceCoinMean_zero (g e : ℕ) : sourceCoinMean (fun (_ : Qubits g) (_ : Qubits e) => 0) = 0 := by
  simp [sourceCoinMean]

variable {S : QFHEScheme} {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

/-- Test the decoded first response and a designated ordered register of the
actual prover immediately after preparation. -/
def firstPreparationEffectTest {n k : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (ref : Fin k ↪ Fin n) (code x : Str) (test : Str → Matrix (Qubits k) (Qubits k) ℂ) : ℝ :=
  sourceCoinMean (g := S.genCoins κ L) (e := S.encCoins κ x.length) fun g e =>
    let key := S.gen κ L (List.ofFn g)
    let ct := S.enc κ key.1 x (List.ofFn e)
    let packet := tup [key.2, ct]
    let ψ := runLayered first.circ (loadX first.inW (padEnc packet) (zeroState n))
    ∑ a : Qubits first.outW.length,
      let φ := project first.outW a ψ
      referenceScore (referenceMarginal ref (Matrix.vecMulVec φ (star φ)))
        (test (decodeFirstReply S key.1 code packet (List.ofFn a)))

/-- The source preparation test on the actual physical first response, averaged
over fresh keys and ciphertext coins. The second circuit is unused. -/
def sourcePreparationTest (S : QFHEScheme) (κ L packetSize data gates reports : ℕ) (hFit : 11 ≤ data)
    (x : Str) (test : Str → Matrix (Qubits 11) (Qubits 11) ℂ) : ℝ :=
  let A := M.toTM2ComputableAux
  let d := (sourcePublic packetSize data gates reports hFit).bounds M
  firstPreparationEffectTest S κ L (attachedFirst A d questionCap) (attachedReference A d questionCap)
    sourceCircuit.code x test

/-- Arbitrary tests of the decoded preparation and retained reference are
correct up to the stated QFHE error. The extra upper-side error is the
possible mass of undersized Eval results, which is itself at most ε. -/
theorem sourcePreparationTest_correct (κ L packetSize data gates reports : ℕ) (hFit : 11 ≤ data)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports)
    (hCompiler : SourceCompilerCorrect S f) (σ ε : ℝ) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ)
    (x : Str) (hx : x.length = Question.frameWidth 9)
    (test : Str → Matrix (Qubits 11) (Qubits 11) ℂ)
    (hTest : ∀ y, (test y).PosSemidef ∧ (1 - test y).PosSemidef) :
    let ideal := idealTest sourceCircuit x (sourceEPR sourceCircuit.k) test
    let physical := sourcePreparationTest M S κ L packetSize data gates reports hFit x test
    ideal - ε ≤ physical ∧ physical ≤ ideal + 2 * ε := by
  let A := M.toTM2ComputableAux
  let d := (sourcePublic packetSize data gates reports hFit).bounds M
  let C := sourceCircuit
  let key (g : Qubits (S.genCoins κ L)) := S.gen κ L (List.ofFn g)
  let ct (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ x.length)) := S.enc κ (key g).1 x (List.ofFn e)
  let E (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ x.length)) := S.eval (key g).2 C.code (ct g e)
  let phys (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ x.length)) : ℝ :=
    let packet := tup [(key g).2, ct g e]
    sourcePreparationPacketTest A d questionCap packet (decodeFirstReply S (key g).1 C.code packet) test
  let exactTest (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ x.length)) : ℝ :=
    evalTest S (E g e) 11 (sourceEPR 11) (key g).1 test
  let bad (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ x.length)) : ℝ :=
    if (E g e).N < 11 then 1 else 0
  have hEach (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ x.length)) :
      0 ≤ phys g e - exactTest g e ∧ phys g e - exactTest g e ≤ bad g e := by
    obtain ⟨hp, hn, hg, hr⟩ := hPackets x hx g e
    by_cases hAux : 11 ≤ (E g e).N
    · have hRaw := hCompiler data gates reports (key g).2 (ct g e) hAux hn hg hr
      have he : phys g e = exactTest g e :=
        sourcePreparationPacket_eq M packetSize data gates reports hFit S (key g).1 (key g).2
          (ct g e) test hp hn hAux hg hr hRaw
      rw [he, sub_self]
      exact ⟨le_rfl, by simp [bad, Nat.not_lt_of_ge hAux]⟩
    · have hSmall := Nat.lt_of_not_ge hAux
      have hz : exactTest g e = 0 := sourceEvalTest_undersized S (E g e) (key g).1 test hSmall
      have hBad : bad g e = 1 := if_pos hSmall
      rw [hz, sub_zero, hBad]
      exact sourcePreparationPacketTest_bounds A d questionCap _ _ _ hTest
  have hDiff : 0 ≤ sourceCoinMean phys - sourceCoinMean exactTest ∧
      sourceCoinMean phys - sourceCoinMean exactTest ≤ sourceCoinMean bad := by
    rw [sourceCoinMean_sub]
    exact ⟨(sourceCoinMean_zero _ _).symm.trans_le (sourceCoinMean_mono fun g e => (hEach g e).1),
      sourceCoinMean_mono fun g e => (hEach g e).2⟩
  have hLen : x.length = C.inW.length := by
    change x.length = sourceCircuit.inW.length
    rw [hx, show sourceCircuit.inW.length = Question.frameWidth 9 from aliceCircuit_input_length ..]
  have hb : sourceCoinMean bad ≤ ε :=
    hCorrect.undersized_probability_le C sourceCircuit_valid hDepth hSize x hLen
  have hIdeal :
      |sourceCoinMean exactTest - idealTest C x (sourceEPR C.k) test| ≤ ε :=
    hCorrect C sourceCircuit_valid hDepth hSize x hLen 11 (sourceEPR C.k)
      (sourceEPR_normalized 11) test hTest
  change idealTest C x (sourceEPR C.k) test - ε ≤ sourceCoinMean phys ∧
    sourceCoinMean phys ≤ idealTest C x (sourceEPR C.k) test + 2 * ε
  have he := abs_le.mp hIdeal
  constructor <;> linarith [hDiff.1, hDiff.2, he.1, he.2]

end

end QSampVerif.HNTest.NativeMeasurement
