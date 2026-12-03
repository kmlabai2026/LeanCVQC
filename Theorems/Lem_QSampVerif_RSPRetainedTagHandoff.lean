import Theorems.Lem_QSampVerif_RSPFreshPrefixPaths
import Theorems.Lem_QSampVerif_RSPCanonicalMBQCPlacement
import Theorems.Lem_QSampVerif_RSPClassicalExecution
import Theorems.Lem_QSampVerif_RSPHonestMBQCPublic

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeRoundSerializer
open NativeEvalProgram HonestSourceEval BoundedStackExecution Turing
open scoped Matrix Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {f : Str → Str}
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
variable {r : ℕ} [NeZero r]

/-- After the same literal report word, the routed interpreter and its
native Bell and SWAP program have identical shared data density. The
formula holds for every report word, including words of the wrong length. -/
theorem rspRoutedTagBounds_rawResponse_marginal (stride : ℕ) (hCompiler : RoutedTagCompilerCorrect f)
    (base : ℕ) (log : RSPAttemptLog) (hStride : base+9 ≤ stride)
    (hKeep : r*r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup) :
    let A := M.toTM2ComputableAux
    let d := rspRoutedTagBounds M r log.attempts stride base
    let E := rspRoutedTagEvalOnLog M r stride base log hStride hKeep hb hn
    let e := dataWire (d.pipeline.layout A)
    let literal : RoundStep (d.width A) := ⟨[],Steane.embedCircuit e E.circ,E.outW.map e⟩
    ∀ (ψ : QState (d.width A)), TagInterpreterReady (d.pipeline.compilerWires A) (fun _ => false) ψ →
    ∀ raw : Str,
      let φ := rawResponse (some (d.step A)) (rspVerifierTagMessage r log) raw ψ
      let χ := rawResponse (some literal) [] raw ψ
      referenceMarginal e (Matrix.vecMulVec φ (star φ)) = referenceMarginal e (Matrix.vecMulVec χ (star χ)) := by
  intro A d E e literal ψ hReady raw φ χ
  let w : List (Fin d.pipeline.data) := E.outW
  have hWidth : w.length = 8*r^2 :=
    rspRoutedTagEval_reportLength r _ _ _ _
  have hLiteralWidth : literal.outW.length = (d.step A).outW.length := by
    change (w.map e).length = _
    rw [List.length_map,hWidth,d.step_reportLength A]
  by_cases hLen : raw.length = (d.step A).outW.length
  · let report : Qubits (d.step A).outW.length := fun i => raw.get ⟨i.val,hLen.symm ▸ i.isLt⟩
    let reply : Qubits d.pipeline.reports := fun j => report (Fin.cast List.length_ofFn.symm j)
    have hReport : List.ofFn report = raw := by
      apply List.ext_getElem
      · rw [List.length_ofFn,hLen]
      · intro i hi hj
        simp only [report,List.getElem_ofFn,List.get_eq_getElem]
    have hReply : List.ofFn reply = raw := by
      rw [← hReport]
      apply List.ext_getElem
      · simp only [List.length_ofFn]
        exact (List.length_ofFn : (d.step A).outW.length = d.pipeline.reports).symm
      · intro i hi hj
        simp only [List.getElem_ofFn]
        rfl
    have hφ : φ = project (d.step A).outW report
        (runLayered (d.step A).circ (loadX (d.step A).inW (padEnc (rspVerifierTagMessage r log)) ψ)) := by
      have h := rawResponse_reply (some (d.step A)) (rspVerifierTagMessage r log) report ψ
      change rawResponse (some (d.step A)) (rspVerifierTagMessage r log) (List.ofFn report) ψ = _ at h
      rw [hReport] at h
      exact h
    have hχ : χ = fun y => if E.outW.map (y ∘ e) = List.ofFn reply then
        runLayered (Steane.embedCircuit e E.circ) ψ y else 0 := by
      funext y
      have hLoad : loadX [] (padEnc []) ψ = ψ := by
        unfold loadX
        have hMask (j : Fin (d.width A)) : xmask [] (padEnc []) j = false := rfl
        simp only [hMask,Bool.xor_false]
      change (if (w.map e).map y = raw then runLayered (Steane.embedCircuit e E.circ) (loadX [] (padEnc []) ψ) y else 0) =
        (if w.map (y ∘ e) = List.ofFn reply then runLayered (Steane.embedCircuit e E.circ) ψ y else 0)
      rw [List.map_map,hReply,hLoad]
    change referenceMarginal e (Matrix.vecMulVec φ (star φ)) = referenceMarginal e (Matrix.vecMulVec χ (star χ))
    rw [hφ,hχ]
    exact rspRoutedTagBounds_reply_marginal M stride hCompiler base log hStride hKeep hb hn ψ hReady report
  · have hRaw (s : RoundStep (d.width A)) (hs : s.outW.length = (d.step A).outW.length) (msg : Str) :
        rawResponse (some s) msg raw ψ = 0 := by
      funext y
      change (if s.outW.map y = raw then _ else _) = 0
      rw [if_neg (fun hy => hLen ((congrArg List.length hy).symm.trans ((List.length_map ..).trans hs)))]
    have hφ : φ = 0 := hRaw (d.step A) rfl _
    have hχ : χ = 0 := hRaw literal hLiteralWidth _
    change referenceMarginal e (Matrix.vecMulVec φ (star φ)) = referenceMarginal e (Matrix.vecMulVec χ (star χ))
    rw [hφ,hχ]

/-- The tag round installed by the concrete honest source compiler has the
same per-report data density as the canonical Bell/SWAP circuit on the
selected physical attempt references. -/
theorem rspPublicRoutedSchedule_tag_marginal {g : Str → Str}
    (B : TM2ComputableInPolyTime (id : Str → Str) id g) [∀ k, Fintype (B.tm.Γ k)]
    (params : PublicSource) (hK : 11 ≤ params.circuit.k) (hCompiler : RoutedTagCompilerCorrect f)
    (N : ℕ) (log : RSPAttemptLog) (hCount : log.attempts = N)
    (hKeep : r*r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup) :
    let A := M.toTM2ComputableAux
    let d := rspPublicRoutedSchedule B M params r N hK
    let keep : RSPTagVertex r ↪ Fin d.attempts := (rspTagChosenAttempts r log hKeep hb hn).trans (Fin.castLEEmb hCount.le)
    let fit : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data := le_rfl
    let literal := CanonicalMBQC.honestLiteralTag A d fit keep
    let e := dataWire (d.tag.pipeline.layout A)
    ∀ (ψ : QState (d.tag.width A)), TagInterpreterReady (d.tag.pipeline.compilerWires A) (fun _ => false) ψ →
    ∀ raw : Str,
      let φ := rawResponse (some (d.tag.step A)) (rspVerifierTagMessage r log) raw ψ
      let χ := rawResponse (some literal) [] raw ψ
      referenceMarginal e (Matrix.vecMulVec φ (star φ)) = referenceMarginal e (Matrix.vecMulVec χ (star χ)) := by
  subst N
  intro A d keep fit literal e ψ hReady raw φ χ
  let stride := d.tag.stride
  let base := d.tag.base
  have h := rspRoutedTagBounds_rawResponse_marginal M stride hCompiler base log d.bankFits hKeep hb hn ψ hReady raw
  let E := rspRoutedTagEvalOnLog M r stride base log d.bankFits hKeep hb hn
  let L : RoundStep (d.tag.width A) := ⟨[],Steane.embedCircuit e E.circ,E.outW.map e⟩
  have hL : L = literal := CanonicalMBQC.honestDataTag_embed A d fit keep
  change referenceMarginal e (Matrix.vecMulVec φ (star φ)) = referenceMarginal e (Matrix.vecMulVec χ (star χ))
  change referenceMarginal e (Matrix.vecMulVec φ (star φ)) =
    referenceMarginal e (Matrix.vecMulVec (rawResponse (some L) [] raw ψ) (star (rawResponse (some L) [] raw ψ))) at h
  rw [hL] at h
  exact h

/-- Run the actual routed tag interpreter and the appended copy schedule.
Each summand carries the literal interpreter report to the verifier and
uses the matching direct Bell/SWAP branch as the MBQC input. -/
theorem rspPublicRoutedSchedule_tagContinuation {g : Str → Str}
    (B : TM2ComputableInPolyTime (id : Str → Str) id g) [∀ k, Fintype (B.tm.Γ k)]
    (params : PublicSource) (hK : 11 ≤ params.circuit.k) (hCompiler : RoutedTagCompilerCorrect f)
    (N : ℕ) (log : RSPAttemptLog) (hCount : log.attempts = N)
    (hKeep : r*r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (copies : List MBQCDimensions) (hCopies : mbqcVertexCount copies ≤ r*r)
    (next : Transcript → Str) (accept : Transcript → Bool) (tr : Transcript)
    (hNext : next tr = rspVerifierTagMessage r log) (k : ℕ) :
    let A := M.toTM2ComputableAux
    let d := rspPublicRoutedSchedule B M params r N hK
    let hData := rspPublicRoutedSchedule_data_fit B M params r N hK copies hCopies
    let Q := routedSourceMBQCProver A d copies hData
    let keep : RSPTagVertex r ↪ Fin d.attempts := (rspTagChosenAttempts r log hKeep hb hn).trans (Fin.castLEEmb hCount.le)
    let literal := CanonicalMBQC.honestLiteralTag A d (show d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data from le_rfl) keep
    let scratch := mbqcVertexCount copies*7
    ∀ (ψ : QState (d.tag.width A)), TagInterpreterReady (d.tag.pipeline.compilerWires A) (fun _ => false) ψ →
    runFrom (party next accept) Q (some [true]) (2*N) (k+1) tr (appendZeroState ψ scratch) =
      ∑ a : Qubits (d.tag.step A).outW.length, runFrom (party next accept) Q (some [true]) (2*N+1) k
        (tr ++ [(next tr,List.ofFn a)]) (appendZeroState (rawResponse (some literal) [] (List.ofFn a) ψ) scratch) := by
  intro A d hData Q keep literal scratch ψ hReady
  let n := d.tag.width A
  let lift := Fin.castLEEmb (Nat.le_add_right n scratch)
  let real := d.tag.step A
  let remapped := remapStep lift real
  let front := (d.sourceSteps A ++ [real]).map (remapStep lift)
  let data := routedComputationBase A d
  let fit := routedComputationBase_fits A d copies hData
  let tail := placedMBQCSteps (n := n+scratch) data n copies fit (Nat.le_refl _)
  have hFront : front.length = 2*N+1 := by
    unfold front
    rw [List.length_map]
    change (d.sourceSteps A ++ [real]).length = _
    rw [List.length_append,d.sourceSteps_length A,List.length_singleton]
    rfl
  have hLookup : Q.steps[2*N]? = some remapped := by
    let core : List (RoundStep (n+scratch)) := front ++ (tail.1 ++ tail.2)
    change core[2*N]? = _
    have hAt : (d.sourceSteps A ++ [real])[2*N]? = some real := by
      have hLen : (d.sourceSteps A).length = 2*N := d.sourceSteps_length A
      rw [← hLen,List.getElem?_append_right le_rfl,Nat.sub_self]
      rfl
    unfold core
    rw [List.getElem?_append_left (by omega)]
    unfold front
    rw [List.getElem?_map]
    change ((d.sourceSteps A ++ [real])[2*N]?).map (remapStep lift) = _
    rw [hAt]
    rfl
  let remainingMass (raw : Str) (χ : QState (n+scratch)) :=
    runFrom (party next accept) Q (some [true]) (2*N+1) k (tr ++ [(next tr,raw)]) χ
  have hCoin (z : ℝ) : (∑ _ : Qubits 0, z) = z := by simp
  change ((2 : ℝ)^0)⁻¹ * (∑ _ : Qubits 0, match Q.steps[2*N]? with
    | none => remainingMass [] (appendZeroState ψ scratch)
    | some s => ∑ a : Qubits s.outW.length, remainingMass (List.ofFn a)
        (project s.outW a (runLayered s.circ (loadX s.inW (padEnc (next tr)) (appendZeroState ψ scratch))))) = _
  simp only [hLookup,pow_zero,inv_one,one_mul,hCoin]
  let term (a : Qubits remapped.outW.length) := remainingMass (List.ofFn a) (response (some remapped) (next tr) (appendZeroState ψ scratch) a)
  change (∑ a, term a) = _
  rw [← (outcomeRemap lift real).sum_comp term]
  apply Finset.sum_congr rfl
  intro a _
  change remainingMass (List.ofFn (outcomeRemap lift real a)) (response (some remapped) (next tr) (appendZeroState ψ scratch)
      (outcomeRemap lift real a)) = remainingMass (List.ofFn a) (appendZeroState (rawResponse (some literal) [] (List.ofFn a) ψ) scratch)
  rw [outcomeRemap_word lift real a,show response (some remapped) (next tr) (appendZeroState ψ scratch)
      (outcomeRemap lift real a) = appendZeroState (response (some real) (next tr) ψ a) scratch from
        remapStep_reply_appendZero scratch real (next tr) a ψ]
  have hReal := rawResponse_reply (some real) (next tr) a ψ
  change rawResponse (some real) (next tr) (List.ofFn a) ψ = _ at hReal
  rw [← hReal]
  let φ := rawResponse (some real) (rspVerifierTagMessage r log) (List.ofFn a) ψ
  let χ := rawResponse (some literal) [] (List.ofFn a) ψ
  have hResponse : rawResponse (some real) (next tr) (List.ofFn a) ψ = φ := by rw [hNext]
  rw [hResponse]
  have h := rspPublicRoutedSchedule_tag_marginal M B params hK hCompiler N log hCount hKeep hb hn ψ hReady (List.ofFn a)
  have hPlacement := routedComputation_dataWire A d copies hData
  have hTail := placedAfterTag_equalDataMarginal (dataWire (d.tag.pipeline.layout A)) data copies
    (wireOffset (d.attempts*d.tag.stride) hData) fit hPlacement φ χ h front next accept k (tr ++ [(next tr,List.ofFn a)])
  unfold remainingMass
  rw [← hFront]
  exact hTail

end

end QSampVerif.HNTest.NativeMeasurement

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMeasurement HonestSourceEval

/-- The literal verifier sends the full prescribed source word through its
public transport cap, for every early transcript including the tag round. -/
theorem rspFront_sourceMessage_eq (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) (plans : List MBQCCopyPlan)
    (tr : Transcript) (packetSize data gates reports : ℕ)
    (hFit : SourcePacketsFit S p.security p.depth packetSize data gates reports)
    (hCap : rspHonestMessageCap p.side (rspAttemptCount p.calibration p.modes.length p.defect) packetSize reports ≤ V.msgBound x)
    (hValid : p.Valid) (hSetup : setup (V.view x tape tr) = p.encode)
    (hEarly : tr.length < 2*rspAttemptCount p.calibration p.modes.length p.defect+1)
    (hSpec : RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape tr
      (2*rspAttemptCount p.calibration p.modes.length p.defect+1) p plans (V.next (V.view x tape tr))) :
    (V.next (V.view x tape tr)).take (V.msgBound x) =
      rspVerifierNext S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) tape (tr.map fun row => row.2.take (V.msgBound x)) := by
  have hWord := (hSpec hValid).1 hEarly hSetup
  rw [hWord,List.take_of_length_le]
  exact (rspVerifierNext_fits p.modes (sourceFirstDecoder p.evalCode) tape _ hFit).trans hCap

/-- Before the Bell tag, the actual clipped verifier message depends only on
the private tape and the public round index. -/
theorem rspFront_indexedMessage_eq (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) (plans : List MBQCCopyPlan)
    (tr : Transcript) (packetSize data gates reports : ℕ)
    (hFit : SourcePacketsFit S p.security p.depth packetSize data gates reports)
    (hCap : rspHonestMessageCap p.side (rspAttemptCount p.calibration p.modes.length p.defect) packetSize reports ≤ V.msgBound x)
    (hValid : p.Valid) (hSetup : setup (V.view x tape tr) = p.encode)
    (hEarly : tr.length < 2*rspAttemptCount p.calibration p.modes.length p.defect)
    (hSpec : RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape tr
      (2*rspAttemptCount p.calibration p.modes.length p.defect+1) p plans (V.next (V.view x tape tr))) :
    (V.next (V.view x tape tr)).take (V.msgBound x) =
      rspIndexedMessage S p.security p.depth p.bits p.calibration p.defect p.modes tape tr.length := by
  rw [rspFront_sourceMessage_eq S setup V x tape keyTape maskTape p plans tr packetSize data gates reports
    hFit hCap hValid hSetup (by omega) hSpec]
  simpa only [List.length_map] using rspVerifierNext_eq_indexedMessage S p.security p.depth p.bits p.calibration
    p.defect p.side p.modes (sourceFirstDecoder p.evalCode) tape (tr.map fun row => row.2.take (V.msgBound x))
      (by simpa only [List.length_map] using hEarly)

end QSampVerif.HNTest
