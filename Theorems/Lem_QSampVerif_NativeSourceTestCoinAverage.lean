import Theorems.Lem_QSampVerif_NativeMarkedConditionalMass
import Theorems.Lem_QSampVerif_NativeArenaFairHistory
import Theorems.Lem_QSampVerif_RSPAttemptCoinSplit

set_option autoImplicit false
set_option maxRecDepth 7300
set_option maxHeartbeats 1400000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativePacket
open scoped BigOperators Classical Matrix

theorem bornWeight_onRegister {n m : ℕ} (e : Fin n ↪ Fin m) (φ : QState n) : bornWeight (Steane.onRegister e φ) = bornWeight φ := by
  simpa only [bornWeight,Bool.true_eq,if_true] using onRegister_event e φ (fun _ => true)

/-- The original test win with fixed generation and encryption coins,
before averaging their independent fair blocks. -/
noncomputable def nativeTestWinMassAtKeys {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first second : RoundStep n)
    (decode : RSPFirstDecoder) (trial : Trial 9) (ψ : QState n)
    (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) : ℝ :=
  let req := RSPAttemptRequest.test trial
  let q := req.first.fixedCode (Question.frameWidth 9)
  let keys := S.gen κ L (List.ofFn g)
  let packet := tup [keys.2,S.enc κ keys.1 q (List.ofFn e)]
  ∑ u : Qubits first.outW.length, ∑ v : Qubits second.outW.length,
    if trial.acceptsReport (compiledCHSHFirstLabel S κ L (Question.frameWidth 9) (g,e,u) q decode) (List.ofFn v) then
      bornWeight (response (some second) req.secondMessage
        (response (some first) packet ψ (show Outcome (some first) from u)) (show Outcome (some second) from v)) else 0

/-- The original test experiment splits exactly into the two fair
cryptographic coin blocks and the literal two-reply Born masses. -/
theorem nativeMarkedTestWinMass_keys_average {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first second : RoundStep n)
    (decode : RSPFirstDecoder) (trial : Trial 9) (ψ : QState n) :
    nativeMarkedTestWinMass S κ L first second decode trial ψ =
      rspFairAverage (fun g => rspFairAverage (fun e => nativeTestWinMassAtKeys S κ L first second decode trial ψ g e)) := by
  classical
  let req := RSPAttemptRequest.test trial
  let q := req.first.fixedCode (Question.frameWidth 9)
  let c := ((2 : ℝ)^S.genCoins κ L)⁻¹ * ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹
  let packet (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) :=
    let keys := S.gen κ L (List.ofFn g)
    tup [keys.2,S.enc κ keys.1 q (List.ofFn e)]
  have hMass (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9)))
      (u : Qubits first.outW.length) (v : Qubits second.outW.length) :
      bornWeight ((nativeUnretainedAttempt S κ L first second req).op ((g,e,u),v) *ᵥ ψ) =
        c * bornWeight (response (some second) req.secondMessage
          (response (some first) (packet g e) ψ (show Outcome (some first) from u)) (show Outcome (some second) from v)) := by
    let input := response (some first) (packet g e) ψ (show Outcome (some first) from u)
    let w : Outcome (some second) := v
    let endMap := response (some second) req.secondMessage
    have hF : compiledCHSHFirstState S κ L (Question.frameWidth 9) first q ψ (g,e,u) = (Real.sqrt c : ℂ) • input := rfl
    have hS : endMap ((Real.sqrt c : ℂ) • input) w = (Real.sqrt c : ℂ) • endMap input w := by
      have h₀ := answerOperator_apply second req.secondMessage v ((Real.sqrt c : ℂ) • input)
      have h₁ := answerOperator_apply second req.secondMessage v input
      exact h₀.symm.trans ((Matrix.mulVec_smul _ _ _).trans (congrArg ((Real.sqrt c : ℂ) • ·) h₁))
    have hState := (nativeUnretainedAttempt_mulVec S κ L first second req ((g,e,u),v) ψ).trans
      ((congrArg (fun input => endMap input w) hF).trans hS)
    exact (congrArg bornWeight hState).trans (bornWeight_scaleSqrt c (by dsimp only [c]; positivity) _)
  unfold nativeMarkedTestWinMass
  simp only [Fintype.sum_prod_type,rspFairAverage,Finset.mul_sum,nativeTestWinMassAtKeys]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [hMass g e u v]
  let pass := trial.acceptsReport (compiledCHSHFirstLabel S κ L (Question.frameWidth 9) (g,e,u) q decode) (List.ofFn v)
  let mass := bornWeight (response (some second) req.secondMessage
    (response (some first) (packet g e) ψ (show Outcome (some first) from u)) (show Outcome (some second) from v))
  change (if pass then c * mass else 0) =
    ((2 : ℝ)^S.genCoins κ L)⁻¹ * (((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹ * (if pass then mass else 0))
  by_cases h : pass = true
  · simp only [if_pos h,c,mul_assoc]
  · simp only [if_neg h,mul_zero]

end QSampVerif.HNTest.NativeLabel
