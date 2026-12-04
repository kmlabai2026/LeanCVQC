import Theorems.Lem_QSampVerif_ProtocolNativeSourceGroupedWindows
import Theorems.Lem_QSampVerif_NativeSourceComplexTimeline

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel
open scoped Classical Matrix

private theorem protocolGroupedSourceEffect_weighted_trace {O : Type*} [Fintype O] [DecidableEq O]
    (S : QFHEScheme) (p : RSPPublicSetup) (V : ClassicalVerifier) (x : Str) (P : Prover)
    (decode : Str → Option O) (later : Str) (log : RSPAttemptLog)
    (weight : O → ℝ) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    (protocolGroupedSourceEffect S p V x P decode weight later log * ρ).trace =
      ∑ o : O, (weight o : ℂ) *
        (protocolGroupedSourceEffect S p V x P decode (fun i => if i = o then 1 else 0) later log * ρ).trace := by
  by_cases h : ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w
  · simp only [protocolGroupedSourceEffect,dif_pos h]
    simp only [nativeAcceptedWeightedEffect_trace]
    apply Finset.sum_congr rfl
    intro o _
    have hCast (i : O) : (((if i = o then 1 else 0) : ℝ) : ℂ) = if i = o then 1 else 0 := by
      split <;> simp
    simp only [hCast,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
  · simp only [protocolGroupedSourceEffect,dif_neg h,Matrix.zero_mul,Matrix.trace_zero,mul_zero,Finset.sum_const_zero]

/-- The accepted original continuation on each output word, evaluated
on one common, possibly signed source prefix. It depends on the retained
source operator and verifier tape, with no choice of terminal test. -/
noncomputable def protocolNativeGroupedReadout (S : QFHEScheme) (p : RSPPublicSetup) (V : ClassicalVerifier)
    (x : Str) (P : Prover) (k width : ℕ) (later : Str)
    (log : List NativeSourcePublicRecord → RSPAttemptLog) (ρ : NativeSourcePublicState P.n k) :
    Qubits width → ℂ :=
  fun o => nativeSourceHistoryObservableComplex P.n k
    (fun records => protocolGroupedSourceEffect S p V x P (fun s => nativeOutputWord width (some s))
      (fun i => if i = o then 1 else 0) later (log records)) ρ

/-- Every weighted test of the common finite readout is the corresponding
original grouped source effect. This remains exact for signed operators. -/
theorem protocolNativeGroupedReadout_weighted (S : QFHEScheme) (p : RSPPublicSetup)
    (V : ClassicalVerifier) (x : Str) (P : Prover) (k width : ℕ) (later : Str)
    (log : List NativeSourcePublicRecord → RSPAttemptLog) (ρ : NativeSourcePublicState P.n k) (weight : Qubits width → ℝ) :
    nativeSourceHistoryObservable P.n k
      (fun records => protocolGroupedSourceEffect S p V x P (fun s => nativeOutputWord width (some s))
        weight later (log records)) ρ =
      ∑ o, weight o * (protocolNativeGroupedReadout S p V x P k width later log ρ o).re := by
  rw [← nativeSourceHistoryObservableComplex_re]
  have hComplex :
      nativeSourceHistoryObservableComplex P.n k
        (fun records => protocolGroupedSourceEffect S p V x P (fun s => nativeOutputWord width (some s))
          weight later (log records)) ρ =
        ∑ o, (weight o : ℂ) * protocolNativeGroupedReadout S p V x P k width later log ρ o := by
    simp only [protocolNativeGroupedReadout,nativeSourceHistoryObservableComplex,Finsupp.lsum_apply,Finsupp.sum,
      LinearMap.coe_mk,AddHom.coe_mk]
    rw [show (∑ o, (weight o : ℂ) * ∑ h ∈ ρ.support,
      (protocolGroupedSourceEffect S p V x P (fun s => nativeOutputWord width (some s))
        (fun i => if i = o then 1 else 0) later (log h) * referenceMarginal (nativeSourceLiveCore P.n k) (ρ h)).trace)
        = ∑ h ∈ ρ.support, ∑ o, (weight o : ℂ) *
          (protocolGroupedSourceEffect S p V x P (fun s => nativeOutputWord width (some s))
            (fun i => if i = o then 1 else 0) later (log h) * referenceMarginal (nativeSourceLiveCore P.n k) (ρ h)).trace by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm]
    exact Finset.sum_congr rfl fun h _ => protocolGroupedSourceEffect_weighted_trace S p V x P
      _ later (log h) weight (referenceMarginal (nativeSourceLiveCore P.n k) (ρ h))
  rw [hComplex,Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ => Complex.re_ofReal_mul _ _

/-- Apply an arbitrary original quantum distinguisher to the accepted
grouped readout after embedding its finite alphabet into strings. -/
theorem acceptedExpectation_protocolNativeGroupedReadout (S : QFHEScheme) (p : RSPPublicSetup)
    (V : ClassicalVerifier) (x : Str) (P : Prover) (k width : ℕ) (later : Str)
    (log : List NativeSourcePublicRecord → RSPAttemptLog) (ρ : NativeSourcePublicState P.n k) (D : QDistinguisher) :
    acceptedExpectation D (finiteNativeOutput (nativeOutputBits width)
      (fun o => (protocolNativeGroupedReadout S p V x P k width later log ρ o).re)) =
      nativeSourceHistoryObservable P.n k
        (fun records => protocolGroupedSourceEffect S p V x P (fun s => nativeOutputWord width (some s))
          (fun o => D.accept (some (nativeOutputBits width o))) later (log records)) ρ := by
  rw [acceptedExpectation_nativeOutput,protocolNativeGroupedReadout_weighted]

end QSampVerif.HNTest.NativeMeasurement
