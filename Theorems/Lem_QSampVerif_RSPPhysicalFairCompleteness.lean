import Theorems.Lem_QSampVerif_RSPRetainedFairCompleteness
import Theorems.Lem_QSampVerif_RSPPhysicalFrontTape

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript

/-- A uniformly sampled fixed-width tape can be split into its independent
source and later verifier coin segments. -/
theorem rspFairAverage_append {a b : ℕ} (f : Qubits (a+b) → ℝ) :
    rspFairAverage f = rspFairAverage (fun suffix : Qubits b =>
      rspFairAverage (fun source : Qubits a => f (Fin.append source suffix))) := by
  let e := qubitsAppendEquiv a b
  let f' (p : Qubits a × Qubits b) := f (e.symm p)
  have hSum : (∑ x, f x) = ∑ y : Qubits b, ∑ x : Qubits a, f (Fin.append x y) := by
    rw [← e.symm.sum_comp f]
    change (∑ x, f' x) = _
    rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  unfold rspFairAverage
  simp only [hSum,pow_add,mul_inv_rev,← Finset.mul_sum,mul_assoc]

/-- A uniform lower bound on each fixed later tape remains valid on the
whole verifier tape. -/
theorem rspFairAverage_append_lower {a b : ℕ} (f : Qubits (a+b) → ℝ) (p : ℝ)
    (h : ∀ suffix : Qubits b, p ≤ rspFairAverage (fun source : Qubits a => f (Fin.append source suffix))) :
    p ≤ rspFairAverage f := by
  rw [rspFairAverage_append,← rspFairAverage_const b p]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h j) (by positivity)

namespace NativeMeasurement

open RSPMBQCSharedReplay HonestSourceEval BoundedStackExecution Turing

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {f g : Str → Str}
variable (B : TM2ComputableInPolyTime (id : Str → Str) id g) [∀ k, Fintype (B.tm.Γ k)]
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

/-- Against the actual compiled preparation verifier, conditioning on the
later private tape gives the full honest physical acceptance bound over
all source coins. The retained Bell and MBQC continuation is included. -/
theorem honestRoutedMBQCFairCompleteness (packetSize data gates reports : ℕ) (hFit : 11 ≤ data)
    (S : QFHEScheme) (hSource : SourceCompilerCorrect S g) (hCompiler : RoutedTagCompilerCorrect f) (setup : Str → Str) (V : ClassicalVerifier) (x suffix keyTape maskTape : Str)
    (p : RSPPublicSetup) [NeZero p.side] (plans : List MBQCCopyPlan) (hCode : p.evalCode = sourceCircuit.code)
    (hValid : p.Valid) (hPlans : ∀ q ∈ plans, q.Valid)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < ((dimensions plans).get i).2)
    (hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports)
    (hCap : rspHonestMessageCap p.side (rspAttemptCount p.calibration p.modes.length p.defect) packetSize reports ≤ V.msgBound x)
    (hM : mbqcPlanVertices plans ≤ p.side*p.side)
    (σ ε : ℝ) (hε : 0 ≤ ε) (hCorrect : S.CorrectWithin p.security p.depth σ ε)
    (hDepth : QAlgorithms.Complexity.depth sourceCircuit.circ ≤ p.depth) (hSize : (sourceCircuit.size : ℝ) ≤ σ)
    (hSetupTrace : ∀ tape : Str, tape.length = rspAttemptCount p.calibration p.modes.length p.defect *
      rspAttemptCoinWidth S p.security p.depth p.bits → ∀ q : Transcript, setup (V.view x (tape++suffix) q) = p.encode)
    (hNext : ∀ tape : Str, tape.length = rspAttemptCount p.calibration p.modes.length p.defect *
      rspAttemptCoinWidth S p.security p.depth p.bits → ∀ q : Transcript, RSPMBQCFrontNextSpec S setup V x (tape++suffix) keyTape maskTape q
      (2*rspAttemptCount p.calibration p.modes.length p.defect+1) p plans (V.next (V.view x (tape++suffix) q)))
    (hOut : ∀ tape : Str, tape.length = rspAttemptCount p.calibration p.modes.length p.defect *
      rspAttemptCoinWidth S p.security p.depth p.bits → ∀ q : Transcript,
      2*rspAttemptCount p.calibration p.modes.length p.defect+1+mbqcPlanEdgeRounds plans ≤ q.length →
      let start := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
      let raw := (q.take start).map fun row => row.2.take (V.msgBound x)
      let decode := sourceFirstDecoder p.evalCode
      let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode (tape++suffix) raw
      let src := rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes decode (tape++suffix) raw
      let keys := rspMBQCKeyList log (mbqcPlanVertices plans) keyTape
      V.output (V.view x (tape++suffix) q) = if src && validateCopies plans start keys maskTape V x q then some [] else none) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let A := M.toTM2ComputableAux
    let params := sourcePublic packetSize data gates reports hFit
    let d := rspPublicRoutedSchedule B M params p.side N (by exact le_rfl)
    let copies := dimensions plans
    let hData := rspPublicRoutedSchedule_data_fit B M params p.side N (by exact le_rfl) copies hM
    let Q := routedSourceMBQCProver A d copies hData
    let k := mbqcPlanEdgeRounds plans + (copies.map Prod.fst).sum
    1 - (Real.exp (-(p.defect : ℝ)/8) + Real.exp (-(9*(p.modes.length : ℝ)/8)) +
      N*(ε+2*((2 : ℝ)^p.bits)⁻¹) + (p.side*p.side : ℕ)*ε) ≤
      rspFairAverage (fun tape : Qubits (N*rspAttemptCoinWidth S p.security p.depth p.bits) =>
        runParty (V.party x (List.ofFn tape++suffix)) Q (2*N+(k+1)) (some [])) := by
  intro N A params d copies hData Q k
  let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
  have hGrid : p.side*p.side ≤ p.modes.length := hValid.2.2.2.2.ge
  let effect (tape : Str) := d.retainedTapeMass (S := S) (κ := p.security) (L := p.depth) (bits := p.bits)
    p.calibration p.defect p.modes hGrid T.effect tape
  have hBound : 1 - (Real.exp (-(p.defect : ℝ)/8) + Real.exp (-(9*(p.modes.length : ℝ)/8)) +
      N*(ε+2*((2 : ℝ)^p.bits)⁻¹) + (p.side*p.side : ℕ)*ε) ≤
      rspFairAverage (fun tape : Qubits (N*rspAttemptCoinWidth S p.security p.depth p.bits) => effect (List.ofFn tape)) :=
    honestRetainedMBQCCompleteness B M p.security p.depth p.bits p.calibration p.defect p.modes packetSize data gates reports hFit
      d.tag le_rfl rfl (Nat.le_add_right ..) hValid.1 hValid.2.1 hValid.2.2.1 hGrid hPackets hSource σ ε hε hCorrect hDepth hSize
      plans hM V x keyTape maskTape (by unfold rspHonestMessageCap at hCap; omega) hCols hModes
  refine hBound.trans_eq (congrArg rspFairAverage (funext fun tape => ?_))
  let source := List.ofFn tape
  have hCoin : source.length = d.attempts*rspAttemptCoinWidth S p.security p.depth p.bits := List.length_ofFn
  have hFull := rspPublicRoutedSchedule_fixedTape B M params (by exact le_rfl) hCompiler S setup V x (source++suffix) keyTape maskTape
    p plans hValid hPlans hModes hCols hPackets hCap hM (hSetupTrace source hCoin) (hNext source hCoin) (hOut source hCoin)
  have h := d.retainedTapeMass_append (S := S) (κ := p.security) (L := p.depth) (bits := p.bits)
    p.calibration p.defect p.modes hGrid T.effect source suffix hCoin
  refine h.symm.trans ?_
  dsimp only at hFull
  rw [hCode] at hFull
  exact hFull.symm

end

end NativeMeasurement

end QSampVerif.HNTest
