import Theorems.Lem_QSampVerif_HNCliffordCHSH
import Theorems.Lem_QSampVerif_NativeForgottenCHSH
import Theorems.Lem_QSampVerif_ChosenChallenge

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

noncomputable def chshEffect {n : ℕ} (second : RoundStep n) : Matrix (Qubits n) (Qubits n) ℂ :=
  let F := second.responseSign (chshSecondQuestion false) reportBit
  let G := second.responseSign (chshSecondQuestion true) reportBit
  (1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix (Qubits n) (Qubits n) ℂ) + (G * F + F * G))

/-- The acceptance of the outcome-forgotten native effect on a single public packet. -/
noncomputable def chshPacketValue {n : ℕ} (first second : RoundStep n) (ψ : QState n)
    (ek ct : Str) : ℝ :=
  ∑ a : Qubits first.outW.length,
    let φ := project first.outW a (runLayered first.circ (loadX first.inW (padEnc (tup [ek, ct])) ψ))
    chshExpect (chshEffect second) (Matrix.vecMulVec φ (star φ))

private theorem chshExpect_dyad_scaleSqrt {A : Type*} [Fintype A] (E : Matrix A A ℂ)
    (c : ℝ) (hc : 0 ≤ c) (φ : A → ℂ) :
    let ξ := Complex.ofReal (Real.sqrt c) • φ
    chshExpect E (Matrix.vecMulVec ξ (star ξ)) = c * chshExpect E (Matrix.vecMulVec φ (star φ)) := by
  dsimp only
  have hDyad : Matrix.vecMulVec (Complex.ofReal (Real.sqrt c) • φ)
      (star (Complex.ofReal (Real.sqrt c) • φ)) = c • Matrix.vecMulVec φ (star φ) := by
    ext i j
    simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, Pi.star_apply,
      smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.real_smul]
    have hRoot : (Complex.ofReal (Real.sqrt c)) ^ 2 = Complex.ofReal c := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hc]
    rw [← hRoot]
    ring
  rw [hDyad]
  simp [chshExpect, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul]

noncomputable def chshExperimentValue {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) (b : Bool) : ℝ :=
  ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
    let keys := S.gen κ L (List.ofFn g)
    ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))⁻¹ *
      ∑ e : Qubits (S.encCoins κ (Question.frameWidth 9)),
        chshPacketValue first second ψ keys.2 (S.enc κ keys.1 (chshFirstQuestion b) (List.ofFn e))

theorem chshExperimentValue_eq_trace {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) (b : Bool) :
    chshExperimentValue S κ L first second ψ b =
      chshExpect (chshEffect second)
        (∑ r : CompiledCHSHRecord S κ L (Question.frameWidth 9) first.outW.length,
          let φ := compiledCHSHFirstState S κ L (Question.frameWidth 9) first (chshFirstQuestion b) ψ r
          Matrix.vecMulVec φ (star φ)) := by
  let c : ℝ := ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))⁻¹
  have hc : 0 ≤ c := by positivity
  rw [chshExpect_sum]
  simp only [chshExperimentValue, chshPacketValue, compiledCHSHFirstState, Fintype.sum_prod_type,
    Finset.mul_sum, ← mul_assoc]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
  exact (chshExpect_dyad_scaleSqrt _ c hc _).symm

theorem cliffordChshHiding_iff {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) (η : ℝ) :
    CliffordChshHiding S κ L first second ψ η ↔
      |chshExperimentValue S κ L first second ψ false - chshExperimentValue S κ L first second ψ true| ≤ η := by
  rw [chshExperimentValue_eq_trace, chshExperimentValue_eq_trace]
  rfl

theorem chshPacketValue_eq_native {n : ℕ} (first second : RoundStep n) (ψ : QState n)
    (ek ct : Str) (wire : Fin n) (hHead : second.outW.head? = some wire) :
    let φ := runLayered first.circ (loadX first.inW (padEnc (tup [ek, ct])) ψ)
    chshPacketValue first second ψ ek ct =
      (∑ x : Qubits (n + 1 + (first.outW.map Fin.succ).length),
        if !(x (NativeForgottenReport.dataWire (n + 1) (first.outW.map Fin.succ).length 0)) then
          ‖runLayered (forgottenCHSHCircuit first.outW second (chshSecondQuestion false)
            (chshSecondQuestion true) wire)
            (NativeForgottenReport.freshReport (first.outW.map Fin.succ)
              (fun y => if y 0 then 0 else φ (Fin.tail y))) x‖ ^ 2 else 0) :=
  (forgottenCHSHCircuit_value first.outW second _ _ wire hHead _).symm

theorem chshFirstQuestion_length (b : Bool) : (chshFirstQuestion b).length = Question.frameWidth 9 :=
  (chsh 9 b false).first.fixedCode_length _
    ((chsh 9 b false).first.code_fits_of_jointSize (by change 0 ≤ 3; decide))

/-- The chosen-question reduction preserves both original coin choices and
the physical acceptance on every generated public packet. -/
theorem cliffordChshHiding_of_challenge {n m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) (prepare decide : RoundStep m)
    (hPrepare : SendsChosenQuestions prepare (fun _ => chshFirstQuestion))
    (hDecide : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (b : Bool),
      let keys := S.gen κ L (List.ofFn g)
      let ct := S.enc κ keys.1 (chshFirstQuestion b) (List.ofFn e)
      (∑ a : Qubits prepare.outW.length, finalResponseOne decide ct
        (project prepare.outW a (runLayered prepare.circ (loadX prepare.inW (padEnc keys.2) (zeroState m))))) =
        chshPacketValue first second ψ keys.2 ct)
    (hValid : (⟨m, [prepare, decide]⟩ : Prover).Valid) (σ η : ℝ)
    (hSize : ((⟨m, [prepare, decide]⟩ : Prover).size : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    CliffordChshHiding S κ L first second ψ η := by
  have hEq (b : Bool) : chosenQuestionAccept S κ L (Question.frameWidth 9) prepare decide
      (fun _ => chshFirstQuestion) b = chshExperimentValue S κ L first second ψ b := by
    unfold chosenQuestionAccept chshExperimentValue
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    let keys := S.gen κ L (List.ofFn g)
    let initial := runLayered prepare.circ (loadX prepare.inW (padEnc keys.2) (zeroState m))
    let k : ℝ := ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))⁻¹
    let ct (e : Qubits (S.encCoins κ (Question.frameWidth 9))) :=
      S.enc κ keys.1 (chshFirstQuestion b) (List.ofFn e)
    change (∑ a : Qubits prepare.outW.length, k * ∑ e, finalResponseOne decide (ct e)
      (project prepare.outW a initial)) = k * ∑ e, chshPacketValue first second ψ keys.2 (ct e)
    simp only [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun e _ => hDecide g e b)
  rw [cliffordChshHiding_iff, ← hEq false, ← hEq true]
  exact chosenQuestion_hiding κ L (Question.frameWidth 9) prepare decide (fun _ => chshFirstQuestion)
    hPrepare (fun _ => chshFirstQuestion_length) hValid σ η hSize hSecure

end QSampVerif.HNTest
