import Theorems.Lem_QSampVerif_NativeFixedTranscript
import Theorems.Lem_QSampVerif_HNIdealReportMass
import Theorems.Lem_QSampVerif_IndependentEnsembleHybrid

set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity HNTest.NativeMeasurement IndependentEnsembleHybrid
open scoped Classical Matrix ComplexOrder MatrixOrder

noncomputable section

private def classicalIdentity (I : Type*) : Matrix I I ℂ :=
  letI : DecidableEq I := Classical.decEq I
  1

/-- The literal native response projected onto one original raw reply. -/
def answerOperator {n : ℕ} (s : RoundStep n) (msg : Str) (a : Qubits s.outW.length) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  reportRows (s.responseMatrix msg) (fun x => decide ((fun i => x (s.outW.get i)) = a))

theorem answerOperator_apply {n : ℕ} (s : RoundStep n) (msg : Str) (a : Qubits s.outW.length)
    (ψ : QState n) :
    answerOperator s msg a *ᵥ ψ = project s.outW a (runLayered s.circ (loadX s.inW (padEnc msg) ψ)) := by
  funext x
  unfold answerOperator
  rw [reportRows_mulVec, s.responseMatrix_mulVec]
  simp only [decide_eq_true_eq, project]
  apply if_congr _ rfl rfl
  exact ⟨fun h i => congrFun h i, fun h => funext h⟩

private theorem answerOperator_complete {n : ℕ} (s : RoundStep n) (msg : Str) :
    (∑ a, (answerOperator s msg a)ᴴ * answerOperator s msg a) = classicalIdentity (Qubits n) := by
  have hu : (s.responseMatrix msg)ᴴ * s.responseMatrix msg = classicalIdentity (Qubits n) := by
    rw [s.responseMatrix_unitary msg]
    ext x y
    by_cases h : x = y <;> simp [classicalIdentity, Matrix.one_apply, h]
  rw [← hu]
  ext u v
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  let a : Qubits s.outW.length := fun i => x (s.outW.get i)
  rw [Finset.sum_eq_single a]
  · simp [answerOperator, reportRows, a]
  · intro b _ hb
    have hb' : (fun i => x (s.outW.get i)) ≠ b := Ne.symm hb
    simp only [answerOperator, reportRows, Matrix.of_apply, hb', decide_false, Bool.false_eq_true,
      if_false, star_zero, zero_mul]
  · simp

/-- Summing all raw reply effects preserves the incoming mass. -/
theorem answerOperator_gram {n : ℕ} (s : RoundStep n) (msg : Str) :
    (∑ a, (answerOperator s msg a)ᴴ * answerOperator s msg a) =
      (1 : Matrix (Qubits n) (Qubits n) ℂ) := by
  rw [answerOperator_complete]
  ext x y
  by_cases h : x = y <;> simp [classicalIdentity, Matrix.one_apply,h]

/-- Pull the final Boolean judgment of an adaptive native continuation back
to its incoming data register. Each summand must use the same literal
report that updates the classical transcript. -/
def adaptiveEffect (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool) :
    ℕ → ℕ → Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ
  | _, 0, tr => if accept tr then classicalIdentity (Qubits P.n) else 0
  | i, k + 1, tr =>
      let msg := next tr
      match P.steps[i]? with
      | none => adaptiveEffect P next accept (i + 1) k (tr ++ [(msg, [])])
      | some s => ∑ a : Qubits s.outW.length,
          (answerOperator s msg a)ᴴ *
            adaptiveEffect P next accept (i + 1) k (tr ++ [(msg, List.ofFn a)]) * answerOperator s msg a

theorem adaptiveEffect_bounded (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool)
    (i k : ℕ) (tr : Transcript) : IndependentEnsembleHybrid.IsEffect (adaptiveEffect P next accept i k tr) := by
  let _ : DecidableEq (Qubits P.n) := Classical.decEq _
  induction k generalizing i tr with
  | zero =>
    cases h : accept tr with
    | false =>
      simp only [adaptiveEffect, h, Bool.false_eq_true, if_false]
      exact ⟨Matrix.PosSemidef.zero, by simpa only [sub_zero] using Matrix.PosSemidef.one⟩
    | true =>
      simp only [adaptiveEffect, h, if_true]
      change IndependentEnsembleHybrid.IsEffect (1 : Matrix (Qubits P.n) (Qubits P.n) ℂ)
      exact ⟨Matrix.PosSemidef.one, by simpa only [sub_self] using Matrix.PosSemidef.zero⟩
  | succ k ih =>
    rw [adaptiveEffect]
    cases hs : P.steps[i]? with
    | none => exact ih _ _
    | some s =>
      let msg := next tr
      let E (a : Qubits s.outW.length) := adaptiveEffect P next accept (i + 1) k (tr ++ [(msg, List.ofFn a)])
      let K := answerOperator s msg
      have hE (a : Qubits s.outW.length) : IndependentEnsembleHybrid.IsEffect (E a) := ih _ _
      change IndependentEnsembleHybrid.IsEffect (∑ a, (K a)ᴴ * E a * K a)
      refine ⟨Matrix.posSemidef_sum _ fun a _ => (hE a).1.conjTranspose_mul_mul_same _, ?_⟩
      have hEq : classicalIdentity (Qubits P.n) - (∑ a, (K a)ᴴ * E a * K a) =
          ∑ a, ((K a)ᴴ * K a - (K a)ᴴ * E a * K a) := by
        rw [Finset.sum_sub_distrib]
        exact congrArg (fun T => T - _) (answerOperator_complete s msg).symm
      change (classicalIdentity (Qubits P.n) - (∑ a, (K a)ᴴ * E a * K a)).PosSemidef
      rw [hEq]
      apply Matrix.posSemidef_sum
      intro a _
      have ha := (hE a).2.conjTranspose_mul_mul_same (K a)
      change ((K a)ᴴ * ((1 : Matrix (Qubits P.n) (Qubits P.n) ℂ) - E a) * K a).PosSemidef at ha
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one] at ha
      exact ha

private theorem quad_pullback {I : Type*} [Fintype I] (K E : Matrix I I ℂ) (ψ : I → ℂ) :
    quad (Kᴴ * E * K) ψ = quad E (K *ᵥ ψ) := by
  unfold quad
  simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]

private theorem quad_sum_real {I R : Type*} [Fintype I] [Fintype R]
    (E : R → Matrix I I ℂ) (ψ : I → ℂ) :
    (quad (∑ a, E a) ψ).re = ∑ a, (quad (E a) ψ).re := by
  simp only [quad, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]

private theorem quad_one_real {I : Type*} [Fintype I] [DecidableEq I] (ψ : I → ℂ) :
    (quad 1 ψ).re = bornWeight ψ := by
  simp only [quad, Matrix.one_mulVec, dotProduct, Pi.star_apply, Complex.re_sum, bornWeight,
    Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]

private theorem zero_coin_sum (w : ℝ) : (∑ _ : Qubits 0, w) = w := by simp

/-- The continuation effect agrees with the actual adaptive sequential
prover, without dephasing any quantum data beyond the literal reports. -/
theorem runFrom_eq_adaptiveEffect (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool)
    (i k : ℕ) (tr : Transcript) (ψ : QState P.n) :
    runFrom (party next accept) P (some [true]) i k tr ψ =
      (quad (adaptiveEffect P next accept i k tr) ψ).re := by
  induction k generalizing i tr ψ with
  | zero =>
    cases h : accept tr with
    | false => simp [runFrom, adaptiveEffect, party, h, quad]
    | true =>
      let _ : DecidableEq (Qubits P.n) := Classical.decEq _
      simpa only [runFrom, adaptiveEffect, party, h, if_true, mul_one, bornWeight, classicalIdentity] using
        (quad_one_real ψ).symm
  | succ k ih =>
    let f (w : Str) (φ : QState P.n) :=
      runFrom (party next accept) P (some [true]) (i + 1) k (tr ++ [(next tr, w)]) φ
    change ((2 : ℝ) ^ (0 : ℕ))⁻¹ * (∑ _ : Qubits 0, match P.steps[i]? with
      | none => f [] ψ
      | some s => ∑ a : Qubits s.outW.length, f (List.ofFn a)
          (project s.outW a (runLayered s.circ (loadX s.inW (padEnc (next tr)) ψ)))) = _
    simp only [pow_zero, inv_one, one_mul, zero_coin_sum, adaptiveEffect]
    cases hs : P.steps[i]? with
    | none => exact ih _ _ _
    | some s =>
      rw [quad_sum_real]
      apply Finset.sum_congr rfl
      intro a _
      rw [quad_pullback, answerOperator_apply]
      exact ih _ _ _

end

end QSampVerif.NativeFixedTranscript
