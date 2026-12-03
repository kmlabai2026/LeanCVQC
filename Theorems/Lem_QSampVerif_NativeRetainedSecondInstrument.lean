import Theorems.Lem_QSampVerif_NativeMarkedFamilySecondReport
import Theorems.Lem_QSampVerif_NativeAdaptiveEffect

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

private def reentryResponseStep {n : ℕ} (B : RoundStep n) (anchor : Fin 9) (message : Str) :
    RoundStep (regularTagWidth n) :=
  ⟨[], inverseNativeCircuit (nativeMarkedExtraction B anchor) ++
      Steane.embedCircuit (regularTagInputWire n) (B.nativeResponse message),
    B.outW.map (regularTagInputWire n)⟩

private def reentryResponseReport {n : ℕ} (B : RoundStep n) (anchor : Fin 9) (message : Str) :
    Qubits B.outW.length ≃ Qubits (reentryResponseStep B anchor message).outW.length :=
  Equiv.arrowCongr (finCongr (List.length_map (regularTagInputWire n)).symm) (Equiv.refl Bool)

private theorem nativeMarkedSecondLinear_eq_answerOperator {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (message : Str) (raw : Qubits B.outW.length) :
    (nativeMarkedSecondLinear B anchor message raw).toMatrix' =
      answerOperator (reentryResponseStep B anchor message) [] (reentryResponseReport B anchor message raw) := by
  have hVec (ψ : QState (regularTagWidth n)) :
      (nativeMarkedSecondLinear B anchor message raw).toMatrix' *ᵥ ψ =
        (answerOperator (reentryResponseStep B anchor message) [] (reentryResponseReport B anchor message raw)) *ᵥ ψ := by
    rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix',nativeMarkedSecondLinear_apply,answerOperator_apply]
    funext x
    rw [nativeChartResponse_apply]
    have hLoad : loadX ([] : List (Fin (regularTagWidth n))) (padEnc []) ψ = ψ := by
      funext y
      change ψ (fun _ => xor (y _) false) = ψ y
      simp only [Bool.xor_false]
    let undo := inverseNativeCircuit (nativeMarkedExtraction B anchor)
    let send := Steane.embedCircuit (regularTagInputWire n) (B.nativeResponse message)
    have hCirc : runLayered (undo ++ send) ψ = runLayered send (runLayered undo ψ) := List.foldl_append ..
    simp only [reentryResponseStep,hLoad,project,← hCirc,undo,send,
      List.get_eq_getElem,List.getElem_map]
    apply if_congr _ rfl rfl
    constructor
    · intro h j
      exact h (Fin.cast (List.length_map (regularTagInputWire n)) j)
    · intro h j
      exact h (Fin.cast (List.length_map (regularTagInputWire n)).symm j)
  ext x y
  have h := congrFun (hVec (Pi.single y 1)) x
  simpa only [Matrix.mulVec_single_one,Matrix.col_apply] using h

/-- Reentry and the reserved second raw reply form a normalized
instrument on the retained chart for arbitrary incoming data. -/
theorem nativeMarkedSecondLinear_krausFamily {n : ℕ} (B : RoundStep n) (anchor : Fin 9) (message : Str) :
    IsKrausFamily (fun raw => (nativeMarkedSecondLinear B anchor message raw).toMatrix') := by
  unfold IsKrausFamily
  simp only [nativeMarkedSecondLinear_eq_answerOperator]
  let K := answerOperator (reentryResponseStep B anchor message) []
  exact (Equiv.sum_comp (reentryResponseReport B anchor message) (fun a => (K a)ᴴ * K a)).trans
    (answerOperator_gram _ _)

/-- An original reply on the core extends unchanged to its initialized
extraction work register, including its measured report coordinates. -/
theorem nativeChartResponse_onRegister {n m : ℕ} (core : Fin n ↪ Fin m) (B : RoundStep n)
    (message : Str) (ψ : QState n) (raw : Qubits B.outW.length) :
    nativeChartResponse core B message (Steane.onRegister core ψ) raw =
      Steane.onRegister core (response (some B) message ψ raw) := by
  funext x
  have hOutside (y : Qubits n) : Steane.outsideZero core (Steane.replaceBits core x y) ↔ Steane.outsideZero core x := by
    constructor
    · intro h i hi
      rw [← Steane.replaceBits_outside core x y i hi]
      exact h i hi
    · intro h i hi
      rw [Steane.replaceBits_outside core x y i hi]
      exact h i hi
  have hInside (y : Qubits n) : Steane.replaceBits core x y ∘ core = y :=
    funext (Steane.replaceBits_inside core x y)
  simp only [nativeChartResponse,Steane.onRegister,hOutside,hInside]
  by_cases hx : Steane.outsideZero core x
  · simp only [if_pos hx]
  · simp only [if_neg hx]
    change response (some B) message 0 raw (x ∘ core) = 0
    have hZero : loadX B.inW (padEnc message) (0 : QState n) = 0 := rfl
    simp only [response,hZero,project]
    have hWord := congrFun (Steane.runLayered_zero B.circ) (x ∘ core)
    change runLayered B.circ (0 : QState n) (x ∘ core) = 0 at hWord
    rw [hWord,ite_self]

/-- A real untouched preparation's extraction and reentry cancel,
leaving exactly the original second reply on the prover's wires. -/
theorem nativeMarkedSecondLinear_real {n : ℕ} (B : RoundStep n) (anchor : Fin 9) (message : Str)
    (raw : Qubits B.outW.length) (ψ : QState n) :
    nativeMarkedSecondLinear B anchor message raw
      (retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ ψ)) =
      Steane.onRegister (regularTagInputWire n) (response (some B) message ψ raw) := by
  rw [nativeMarkedSecondLinear_apply,run_nativeMarkedExtraction_reentry_real,nativeChartResponse_onRegister]

end QSampVerif.HNTest.NativeLabel
