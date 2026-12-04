import Theorems.Lem_QSampVerif_ProtocolNativeGroupedReadout
import Theorems.Lem_QSampVerif_ProtocolTargetGroupedReadout
import Theorems.Lem_QSampVerif_NativeAdaptiveResourceCut

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 11500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout HonestSourceEval NativeFixedTranscript NativeLabel
open scoped Classical Matrix
attribute [local irreducible] protocolScale protocolPreparationFrontSetup

/-- The original grouped source effect at one accepted symbol is the
literal original continuation on the corresponding source record,
before taking real parts or separating any positive input sectors. -/
theorem protocolGroupedSourceOutcome_eq_nativeOutput
    {S : QFHEScheme} {b : ℕ} {V : ClassicalVerifier}
    {suffix offset : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (p : RSPPublicSetup) (later : Str)
    (log : RSPAttemptLog) (tape : Str) (history : Transcript)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (width : ℕ) (z : Qubits width) :
    let x := commonInput lam C
    let stop := 2*rspAttemptCount p.calibration p.modes.length p.defect
    p = protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length tape) →
    ProtocolSourceLogRealized S p (V.msgBound x) later log (tape,history) →
    (protocolGroupedSourceEffect S p V x P (fun s => nativeOutputWord width (some s))
      (fun w => if w = z then 1 else 0) later log * ρ).trace =
      verifierAcceptedSuffix V P x tape stop (V.rounds x-stop) history ρ (List.ofFn z) := by
  intro x stop hSetup hReal
  rw [hSuffix.groupedEffect_eq_literal P (fun s => nativeOutputWord width (some s))
    (fun w => if w = z then 1 else 0) lam C p later log tape history hSetup hReal,
    nativeAcceptedWeightedEffect_trace]
  have hCast (w : Qubits width) : ((((if w = z then 1 else 0) : ℝ)) : ℂ) = if w = z then 1 else 0 := by
    split <;> simp
  simp only [hCast,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hDecode (w : Option Str) : (w.bind fun s => nativeOutputWord width (some s)) = nativeOutputWord width w := by
    cases w <;> rfl
  have hOutput : (fun tr => (V.output (V.view x tape tr)).bind (fun s => nativeOutputWord width (some s))) =
      fun tr => nativeOutputWord width (V.output (V.view x tape tr)) := by
    funext tr
    exact hDecode _
  rw [hOutput]
  exact (targetNativeAcceptedOutput_decode P
    (fun tr => (V.next (V.view x tape tr)).take (V.msgBound x)) (fun tr => V.output (V.view x tape tr))
    stop (V.rounds x-stop) history ρ z).trans rfl

/-- Splice the same grouped source outcome at the exact original
resource-to-target clock. Every retained matrix is the joint physical
prefix on that raw path, with its original private tape and transcript. -/
theorem protocolGroupedSourceOutcome_targetCut
    {S : QFHEScheme} {b : ℕ} {V : ClassicalVerifier}
    {suffix offset : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (p : RSPPublicSetup) (later : Str)
    (log : RSPAttemptLog) (tape : Str) (history : Transcript) (start : ℕ) (admit : Transcript → Bool)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (width : ℕ) (z : Qubits width) :
    let x := commonInput lam C
    let stop := 2*rspAttemptCount p.calibration p.modes.length p.defect
    let count := (targetReadRounds lam C).length
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let output (tr : Transcript) := V.output (V.view x tape tr)
    let beforeTarget := start-stop
    p = protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length tape) →
    ProtocolSourceLogRealized S p (V.msgBound x) later log (tape,history) →
    stop ≤ start → V.rounds x = start+count →
    (∀ a : Path P stop beforeTarget,
      let tr := adaptiveResourceHistory P next stop beforeTarget a history
      admit tr = false → ∀ τ, tr <+: τ → output τ = none) →
    (protocolGroupedSourceEffect S p V x P (fun s => nativeOutputWord width (some s))
      (fun w => if w = z then 1 else 0) later log * ρ).trace =
      ∑ a : Path P stop beforeTarget,
        let tr := adaptiveResourceHistory P next stop beforeTarget a history
        let K := adaptivePathKraus P next stop beforeTarget a history
        if admit tr then nativeAcceptedOutput P next output start count tr (K * ρ * Kᴴ) (List.ofFn z) else 0 := by
  intro x stop count next output beforeTarget hSetup hReal hStart hEnd hReject
  have hPrefix : stop+beforeTarget = start := Nat.add_sub_of_le hStart
  have hRounds : V.rounds x-stop = beforeTarget+count := by omega
  have h := protocolGroupedSourceOutcome_eq_nativeOutput hSuffix P lam C p later log tape history ρ width z hSetup hReal
  change _ = verifierAcceptedSuffix V P x tape stop (V.rounds x-stop) history ρ (List.ofFn z) at h
  refine h.trans ?_
  change nativeAcceptedOutput P next output stop (V.rounds x-stop) history ρ (List.ofFn z) = _
  rw [hRounds]
  have hCut := nativeAcceptedOutput_resourceCut P next output admit stop beforeTarget count history hReject ρ (List.ofFn z)
  rw [hPrefix] at hCut
  exact hCut

/-- The complete original grouped source readout has one exact
resource-cut sum. A realized log contributes its signed joint
density on the literal target transcript. An unrealized log has zero
output by the original grouped source definition. -/
theorem protocolNativeGroupedReadout_eq_targetCut
    {S : QFHEScheme} {b : ℕ} {V : ClassicalVerifier}
    {suffix offset : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (p : RSPPublicSetup) (later : Str)
    (k width start : ℕ) (log : List NativeSourcePublicRecord → RSPAttemptLog)
    (ρ : NativeSourcePublicState P.n k) (admit : Str → Transcript → Bool) (z : Qubits width) :
    let x := commonInput lam C
    let stop := 2*rspAttemptCount p.calibration p.modes.length p.defect
    let count := (targetReadRounds lam C).length
    let beforeTarget := start-stop
    let next (tape : Str) (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let output (tape : Str) (tr : Transcript) := V.output (V.view x tape tr)
    stop ≤ start → V.rounds x = start+count →
    (∀ r ∈ ρ.support, ∀ w, ProtocolSourceLogRealized S p (V.msgBound x) later (log r) w →
      p = protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
        (protocolRosterPlansFromTape lam C (offset x).length w.1)) →
    (∀ r ∈ ρ.support, ∀ w, ProtocolSourceLogRealized S p (V.msgBound x) later (log r) w →
      ∀ a : Path P stop beforeTarget,
      let tr := adaptiveResourceHistory P (next w.1) stop beforeTarget a w.2
      admit w.1 tr = false → ∀ τ, tr <+: τ → output w.1 τ = none) →
    protocolNativeGroupedReadout S p V x P k width later log ρ z =
      ∑ r ∈ ρ.support, if h : ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later (log r) w then
        let w := h.choose
        let D := referenceMarginal (nativeSourceLiveCore P.n k) (ρ r)
        ∑ a : Path P stop beforeTarget,
          let tr := adaptiveResourceHistory P (next w.1) stop beforeTarget a w.2
          let K := adaptivePathKraus P (next w.1) stop beforeTarget a w.2
          if admit w.1 tr then nativeAcceptedOutput P (next w.1) (output w.1) start count tr (K * D * Kᴴ) (List.ofFn z) else 0
      else 0 := by
  intro x stop count beforeTarget next output hStart hEnd hSetup hReject
  simp only [protocolNativeGroupedReadout,nativeSourceHistoryObservableComplex,Finsupp.lsum_apply,Finsupp.sum,
    LinearMap.coe_mk,AddHom.coe_mk]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases h : ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later (log r) w
  · simp only [dif_pos h]
    exact protocolGroupedSourceOutcome_targetCut hSuffix P lam C p later (log r) h.choose.1 h.choose.2 start
      (admit h.choose.1) (referenceMarginal (nativeSourceLiveCore P.n k) (ρ r)) width z
      (hSetup r hr h.choose h.choose_spec) h.choose_spec hStart hEnd (hReject r hr h.choose h.choose_spec)
  · simp only [dif_neg h,protocolGroupedSourceEffect,Matrix.zero_mul,Matrix.trace_zero]


end QSampVerif.HNTest.NativeMeasurement
