import Theorems.Lem_QSampVerif_ProtocolNativeSourceSuffix

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- The clipped original RSP verifier log after all source attempts. -/
def protocolSourceLogOf (S : QFHEScheme) (p : RSPPublicSetup) (cap : ℕ)
    (tape : Str) (history : Transcript) : RSPAttemptLog :=
  rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes (sourceFirstDecoder p.evalCode)
    tape (history.map fun row => row.2.take cap)

/-- An original history realizing one grouped RSP log and one fixed
post-source private tape. The actual early packets remain available in
the realizing history. -/
def ProtocolSourceLogRealized (S : QFHEScheme) (p : RSPPublicSetup) (cap : ℕ)
    (later : Str) (log : RSPAttemptLog) (w : Str × Transcript) : Prop :=
  let N := rspAttemptCount p.calibration p.modes.length p.defect
  w.2.length = 2*N ∧ w.1.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits) = later ∧
    protocolSourceLogOf S p cap w.1 w.2 = log

/-- The accepted continuation effect of an original grouped log. On logs
with no realization, the zero extension keeps this a positive contraction. -/
noncomputable def protocolGroupedSourceEffect {O : Type*} [Fintype O] [DecidableEq O]
    (S : QFHEScheme) (p : RSPPublicSetup) (V : ClassicalVerifier) (x : Str)
    (P : Prover) (decode : Str → Option O) (weight : O → ℝ) (later : Str) (log : RSPAttemptLog) :
    Matrix (Qubits P.n) (Qubits P.n) ℂ :=
  let n := 2*rspAttemptCount p.calibration p.modes.length p.defect
  if h : ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w then
    let w := Classical.choose h
    nativeAcceptedWeightedEffect P (fun history => (V.next (V.view x w.1 history)).take (V.msgBound x))
      (fun history => (V.output (V.view x w.1 history)).bind decode) n (V.rounds x-n) w.2 weight
  else 0

/-- Every grouped log gives a positive contraction for a physical
bounded terminal test. -/
theorem protocolGroupedSourceEffect_isEffect {O : Type*} [Fintype O] [DecidableEq O]
    (S : QFHEScheme) (p : RSPPublicSetup) (V : ClassicalVerifier) (x : Str) (P : Prover)
    (decode : Str → Option O) (weight : O → ℝ) (hWeight : ∀ o, 0 ≤ weight o ∧ weight o ≤ 1)
    (later : Str) (log : RSPAttemptLog) :
    IndependentEnsembleHybrid.IsEffect (protocolGroupedSourceEffect S p V x P decode weight later log) := by
  let _ : DecidableEq (Qubits P.n) := Classical.decEq _
  unfold protocolGroupedSourceEffect
  dsimp only
  split
  · exact nativeAcceptedWeightedEffect_isEffect P _ _ _ _ _ _ hWeight
  · exact ⟨Matrix.PosSemidef.zero,by rw [sub_zero]; exact Matrix.PosSemidef.one⟩

/-- Any original history realizing a grouped log yields exactly the
same accepted continuation as the grouped observable. -/
theorem ProtocolNativeSourceSuffixCallbacks.groupedEffect_eq_literal {S : QFHEScheme} {b : ℕ} {V : ClassicalVerifier}
    {suffix offset : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (h : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (decode : Str → Option O) (weight : O → ℝ)
    (lam : ℕ) (C : TargetCircuit) (p : RSPPublicSetup) (later : Str) (log : RSPAttemptLog) (tape : Str) (history : Transcript) :
    let x := commonInput lam C
    let n := 2*rspAttemptCount p.calibration p.modes.length p.defect
    p = protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length tape) →
    ProtocolSourceLogRealized S p (V.msgBound x) later log (tape,history) →
    protocolGroupedSourceEffect S p V x P decode weight later log =
      nativeAcceptedWeightedEffect P (fun tr => (V.next (V.view x tape tr)).take (V.msgBound x))
        (fun tr => (V.output (V.view x tape tr)).bind decode) n (V.rounds x-n) history weight := by
  intro x n hp hReal
  subst p
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
    (protocolRosterPlansFromTape lam C (offset x).length tape)
  unfold protocolGroupedSourceEffect
  dsimp only
  rw [dif_pos ⟨(tape,history),hReal⟩]
  have hRep := Classical.choose_spec (show ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w from ⟨(tape,history),hReal⟩)
  let w := Classical.choose (show ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w from ⟨(tape,history),hReal⟩)
  have hLength : history.length = n := hReal.1
  have hLength' : w.2.length = n := hRep.1
  have hTape : tape.drop ((rspAttemptCount p.calibration p.modes.length p.defect)*
      rspAttemptCoinWidth S p.security p.depth p.bits) =
    w.1.drop ((rspAttemptCount p.calibration p.modes.length p.defect)*
      rspAttemptCoinWidth S p.security p.depth p.bits) := hReal.2.1.trans hRep.2.1.symm
  have hLog : protocolSourceLogOf S p (V.msgBound x) tape history =
      protocolSourceLogOf S p (V.msgBound x) w.1 w.2 := hReal.2.2.trans hRep.2.2.symm
  exact (h.weightedEffect_eq P decode weight lam C tape w.1 history w.2 hLength hLength' hTape hLog).symm

end QSampVerif.HNTest.NativeMeasurement
