import Theorems.Lem_QSampVerif_NativeComplexConjugation
import Theorems.Lem_QSampVerif_NativeAdaptiveEffect

set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 11200

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript HNTest
open scoped Matrix Classical

noncomputable section

/-- The conjugated native round reads and writes the same classical
wires, implementing the conjugate of every original gate in order. -/
@[reducible] def RoundStep.conjugated {n : ℕ} (s : RoundStep n) : RoundStep n :=
  {s with circ := conjugateNativeCircuit s.circ}

/-- The original prover with every quantum gate conjugated in the
computational basis. Its messages, raw replies and clock stay fixed. -/
@[reducible] def Prover.conjugated (P : Prover) : Prover :=
  ⟨P.n,P.steps.map RoundStep.conjugated⟩

theorem Prover.conjugated_valid (P : Prover) (hP : P.Valid) : P.conjugated.Valid := by
  intro s hs
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
  exact ⟨(hP a ha).1,(hP a ha).2.1,conjugateNativeCircuit_valid a.circ⟩

/-- At each exact raw reply the conjugated prover applies the entrywise
conjugate of the original rectangular response. -/
theorem RoundStep.conjugated_answerOperator {n : ℕ} (s : RoundStep n) (msg : Str)
    (raw : Qubits s.outW.length) :
    answerOperator s.conjugated msg raw = (answerOperator s msg raw).map star := by
  have hKet (ψ : QState n) : answerOperator s.conjugated msg raw *ᵥ (fun y => star (ψ y)) =
      fun y => star ((answerOperator s msg raw *ᵥ ψ) y) := by
    rw [answerOperator_apply,answerOperator_apply]
    change project s.outW raw (runLayered (conjugateNativeCircuit s.circ)
      (fun y => star (loadX s.inW (padEnc msg) ψ y))) =
        fun y => star (project s.outW raw (runLayered s.circ (loadX s.inW (padEnc msg) ψ)) y)
    rw [conjugateNativeCircuit_run]
    funext y
    unfold project
    split <;> simp only [star_zero]
  ext x y
  have h := hKet (Pi.single y 1)
  have hBasis : (fun z => star ((Pi.single y 1 : QState n) z)) = Pi.single y 1 := by
    funext z
    by_cases h : z = y <;> simp [h]
  rw [hBasis,Matrix.mulVec_single_one,Matrix.mulVec_single_one] at h
  exact congrFun h x

theorem nativeMatrix_mapStar_sum {A B I : Type*} [Fintype I] (F : I → Matrix A B ℂ) :
    (∑ i, F i).map star = ∑ i, (F i).map star := by
  ext x y
  simp only [Matrix.map_apply,Matrix.sum_apply]
  exact map_sum (starRingEnd ℂ) (fun i => F i x y) Finset.univ

theorem nativeMatrix_mapStar_mul {A B C : Type*} [Fintype B]
    (F : Matrix A B ℂ) (G : Matrix B C ℂ) : (F*G).map star = F.map star * G.map star :=
  Matrix.map_mul (f := starRingEnd ℂ)

theorem nativeMatrix_mapStar_adjoint {A B : Type*} (M : Matrix A B ℂ) :
    Mᴴ.map star = (M.map star)ᴴ := rfl

/-- Every actual accepted native continuation has the conjugate
effect for the conjugated strategy, with the same literal classical
verifier callbacks, complete raw replies, and accepted output event. -/
theorem adaptiveEffect_conjugated (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool)
    (start count : ℕ) (history : Transcript) :
    adaptiveEffect P.conjugated next accept start count history =
      (adaptiveEffect P next accept start count history).map star := by
  induction count generalizing start history with
  | zero =>
    ext a b
    unfold adaptiveEffect
    split
    · let _ : DecidableEq (Qubits P.n) := Classical.decEq _
      change (1 : Matrix (Qubits P.n) (Qubits P.n) ℂ) a b =
        (1 : Matrix (Qubits P.n) (Qubits P.n) ℂ).map star a b
      by_cases h : a = b <;> simp [Matrix.map_apply,Matrix.one_apply,h]
    · simp only [Matrix.map_apply,Matrix.zero_apply,star_zero]
  | succ count ih =>
    have hStep : P.conjugated.steps[start]? = (P.steps[start]?).map RoundStep.conjugated := List.getElem?_map
    rw [adaptiveEffect,adaptiveEffect,hStep]
    cases h : P.steps[start]? with
    | none =>
      exact ih _ _
    | some s =>
      change (∑ a : Qubits s.outW.length, (answerOperator s.conjugated (next history) a)ᴴ *
        adaptiveEffect P.conjugated next accept (start+1) count (history++[(next history,List.ofFn a)]) *
        answerOperator s.conjugated (next history) a) = _
      rw [nativeMatrix_mapStar_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp only [RoundStep.conjugated_answerOperator,ih,nativeMatrix_mapStar_mul,nativeMatrix_mapStar_adjoint]

/-- The entrywise conjugation of an original quantum effect and source
density preserves the real payoff, including signed cross terms. -/
theorem nativeMatrix_mapStar_payoff {A : Type*} [Fintype A] (E ρ : Matrix A A ℂ) :
    (E.map star * ρ.map star).trace.re = (E*ρ).trace.re := by
  rw [← nativeMatrix_mapStar_mul]
  have h (X : Matrix A A ℂ) : (X.map star).trace = star X.trace := by
    change ∑ i, (starRingEnd ℂ) (X i i) = (starRingEnd ℂ) (∑ i, X i i)
    rw [map_sum]
  rw [h]
  rfl

end

end QSampVerif
