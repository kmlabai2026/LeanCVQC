import Theorems.Lem_QSampVerif_ProtocolGroupedSourceEffect
import Theorems.Lem_QSampVerif_NativeSourceAttemptPathLogs

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 6500

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity

/-- Grouping raw replies into attempts depends only on the messages sent
within the recorded window. -/
theorem attemptPathTranscript_congr (P : Prover) (left right : ℕ → Str)
    (start n : ℕ) (path : AttemptPath P start n)
    (h : ∀ j, start ≤ j → j < start+2*n → left j = right j) :
    attemptPathTranscript P left start n path = attemptPathTranscript P right start n path := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rcases path with ⟨⟨a,b⟩,tail⟩
    simp only [attemptPathTranscript,h start le_rfl (by omega),h (start+1) (by omega) (by omega)]
    exact congrArg₂ List.cons rfl (congrArg₂ List.cons rfl (ih _ tail (fun j hj hk => h j (by omega) (by omega))))

/-- A weighted raw branch state uses precisely the two messages for
each attempt's measured replies. -/
theorem weightedAttemptPathState_congr (P : Prover) (left right : ℕ → Str) (scale : ℕ → ℂ)
    (i n : ℕ) (path : AttemptPath P (2*i) n) (ψ : QState P.n)
    (h : ∀ j, 2*i ≤ j → j < 2*i+2*n → left j = right j) :
    weightedAttemptPathState P left scale i n path ψ = weightedAttemptPathState P right scale i n path ψ := by
  induction n generalizing i ψ with
  | zero => rfl
  | succ n ih =>
    rcases path with ⟨⟨a,b⟩,tail⟩
    simp only [weightedAttemptPathState,h (2*i) le_rfl (by omega),h (2*i+1) (by omega) (by omega)]
    apply ih
    intro j hj hk
    exact h j (by omega) (by omega)

end QSampVerif.NativeFixedTranscript

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript HonestSourceEval NativeLabel
open scoped Classical Matrix

/-- Evaluating the grouped source log on an original measured attempt
path gives its exact literal accepted continuation effect. -/
theorem ProtocolNativeSourceSuffixCallbacks.groupedEffect_eq_attemptPath {S : QFHEScheme} {b : ℕ}
    {V : ClassicalVerifier} {suffix offset : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (h : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (decode : Str → Option O) (weight : O → ℝ)
    (lam : ℕ) (C : TargetCircuit) (p : RSPPublicSetup) (later : Str)
    (hCode : p.evalCode = sourceCircuit.code) {packetSize data gates reports : ℕ}
    (hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports)
    (hCap : reports ≤ V.msgBound (commonInput lam C)) (hNine : 9 ≤ V.msgBound (commonInput lam C)) :
    let x := commonInput lam C
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    ∀ (setup : Fin N → RSPAttemptSetupCoins p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
      (path : AttemptPath P 0 N) (msg : ℕ → Str),
      let tape := List.ofFn ((rspCoinTapeSections S p.security p.depth p.bits N).symm (setup,cipher)) ++ later
      let coins := rspSourceSectionCoins setup cipher
      let req := rspIndexedRequest p.calibration p.defect p.modes coins
      let out := (sourceInitialAttemptArrayEquiv P N).symm path
      let raw := nativeSourceRawArray P out
      let records := (List.finRange N).map fun i =>
        nativeSourceIndexedRecord (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes coins raw i.val
      let tr := attemptPathTranscript P msg 0 N path
      p = protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
        (protocolRosterPlansFromTape lam C (offset x).length tape) →
      protocolGroupedSourceEffect S p V x P decode weight later (nativeSourceGroupedLog p.modes.length req records) =
        nativeAcceptedWeightedEffect P (fun hist => (V.next (V.view x tape hist)).take (V.msgBound x))
          (fun hist => (V.output (V.view x tape hist)).bind decode) (2*N) (V.rounds x-2*N) tr weight := by
  intro x N setup cipher path msg tape coins req out raw records tr hp
  apply h.groupedEffect_eq_literal P decode weight lam C p later _ tape tr hp
  have hPath : sourceInitialAttemptArrayEquiv P N out = path := (sourceInitialAttemptArrayEquiv P N).apply_symm_apply path
  have hLog := nativeSourceGroupedLog_eq_literal P p.calibration p.defect p.modes setup cipher out later msg hPackets hCap hNine
  change nativeSourceGroupedLog p.modes.length req ((List.finRange N).map fun i =>
    nativeSourceIndexedRecord (sourceFirstDecoder sourceCircuit.code) p.calibration p.defect p.modes coins raw i.val) =
    rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes (sourceFirstDecoder sourceCircuit.code)
      tape ((attemptPathTranscript P msg 0 N (sourceInitialAttemptArrayEquiv P N out)).map fun row =>
        row.2.take (V.msgBound x)) at hLog
  rw [hPath,← hCode] at hLog
  refine ⟨?_,?_,hLog.symm⟩
  · change (attemptPathTranscript P msg 0 N path).length = 2*N
    rw [← (pathAttemptEquiv P 0 N).apply_symm_apply path,attemptPathTranscript_eq,pathTranscript_length]
  · let source := List.ofFn ((rspCoinTapeSections S p.security p.depth p.bits N).symm (setup,cipher))
    have hSource : source.length = N*rspAttemptCoinWidth S p.security p.depth p.bits := List.length_ofFn
    change (source++later).drop (N*rspAttemptCoinWidth S p.security p.depth p.bits) = later
    rw [← hSource,List.drop_left]

end QSampVerif.HNTest.NativeMeasurement
