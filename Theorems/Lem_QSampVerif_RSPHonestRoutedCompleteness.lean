import Theorems.Lem_QSampVerif_RSPRetainedRoutingRuntime
import Theorems.Lem_QSampVerif_RSPClassicalExecution

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeEvalProgram
open BoundedStackExecution Turing IndependentEnsembleHybrid
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {r : ℕ} [NeZero r] {S : QFHEScheme} {f tagFn : Str → Str}
variable (M : TM2ComputableInPolyTime (id : Str → Str) id tagFn) [∀ k, Fintype (M.tm.Γ k)]

/-- On the full physical input, routing the retained computation wires
preserves the ordinary chronological Bell acceptance effect. -/
theorem rspRoutedTagBounds_bellEffectCorrect (hCompiler : RoutedTagCompilerCorrect tagFn)
    (N stride base : ℕ) : (rspRoutedTagBounds M r N stride base).BellEffectCorrect M.toTM2ComputableAux N := by
  intro log hCount
  subst N
  let A := M.toTM2ComputableAux
  let d := rspRoutedTagBounds M r log.attempts stride base
  intro hStride hFit hKeep hb hn
  let bank := d.attemptBank log.attempts hStride hFit
  let keep := rspTagChosenAttempts r log hKeep hb hn
  let output := rspRoutedTagOutput r log.attempts stride
  let apart : ∀ p v, bank p ≠ output v := rspRoutedTagOutput_disjoint M r log.attempts stride base hStride
  let E := rspRoutedTagEval bank keep output apart
  let ports := rspTagIncidenceWire r bank keep
  let B := rspTagEval r d.pipeline.data ports
  let e := dataWire (d.pipeline.layout A)
  let pass := rspTagReplyAccepted r log
  let packet := rspVerifierTagMessage r log
  let routed : RoundStep (d.width A) := ⟨[], Steane.embedCircuit e E.circ, E.outW.map e⟩
  let bell : RoundStep (d.width A) := ⟨[], Steane.embedCircuit e B.circ, B.outW.map e⟩
  dsimp only
  intro ψ hReady
  change (quad (nativeRoundEffect (d.step A) packet pass) ψ).re =
    (quad (nativeRoundEffect bell [] pass) ψ).re
  have hPhysical : (quad (nativeRoundEffect (d.step A) packet pass) ψ).re =
      (quad (nativeRoundEffect routed [] pass) ψ).re :=
    rspRoutedTagBounds_effect M r stride hCompiler base log hStride hKeep hb hn pass ψ hReady
  refine hPhysical.trans ?_
  change (quad (nativeRoundEffect ⟨[], Steane.embedCircuit e E.circ, E.outW.map e⟩ [] pass) ψ).re =
    (quad (nativeRoundEffect ⟨[], Steane.embedCircuit e B.circ, B.outW.map e⟩ [] pass) ψ).re
  rw [nativeRoundEffect_embedded e E.circ E.outW pass ψ, nativeRoundEffect_embedded e B.circ B.outW pass ψ]
  exact Finset.sum_congr rfl fun s _ => rspTagRoutedStep_effect bank keep output apart [] pass
    (fun u => ψ ((wireSubsetBasisEquiv e).symm (u, s)))

variable (B : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (B.tm.Γ k)]

/-- The honest source and the actual routed-tag interpreter pass with the
same fully averaged bound while providing the retained computation bank
in chronological vertex order. -/
theorem honestSourceRoutedTagCompleteness (κ L bits C₀ depth : ℕ) (modes : List RSPComputationMode)
    (packetSize data gates reports stride : ℕ) (hFit : 11 ≤ data)
    (hStride : scheduleWidth B.toTM2ComputableAux ((sourcePublic packetSize data gates reports hFit).bounds B)
      questionCap ≤ stride)
    (hC₀ : 1 ≤ C₀) (hd : 0 < depth) (hdK : depth ≤ modes.length) (hGrid : r * r ≤ modes.length)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports)
    (hCompiler : SourceCompilerCorrect S f) (hTag : RoutedTagCompilerCorrect tagFn)
    (σ ε : ℝ) (hε : 0 ≤ ε) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : QAlgorithms.Complexity.depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ) :
    let N := rspAttemptCount C₀ modes.length depth
    let B₀ := B.toTM2ComputableAux
    let src := (sourcePublic packetSize data gates reports hFit).bounds B
    let tag := rspRoutedTagBounds M r N stride (src.pipeline.width B₀)
    let d := HonestRSPSchedule.fromSource B₀ tag N src questionCap (by exact le_rfl) hStride rfl (Nat.le_add_right ..)
    let P := d.prover M.toTM2ComputableAux
    let W := rspAttemptCoinWidth S κ L bits
    1 - (Real.exp (-(depth : ℝ) / 8) + Real.exp (-(9 * (modes.length : ℝ) / 8)) +
      N * (ε + 2 * ((2 : ℝ) ^ bits)⁻¹) + (r * r : ℕ) * ε) ≤
      rspFairAverage (fun tape : Qubits (N * W) =>
        runParty (rspTagTapeParty S κ L bits C₀ depth r modes (sourceFirstDecoder sourceCircuit.code)
          (List.ofFn tape)) P (2 * N + 1) (some [true])) := by
  let N := rspAttemptCount C₀ modes.length depth
  let base := ((sourcePublic packetSize data gates reports hFit).bounds B).pipeline.width B.toTM2ComputableAux
  let tag := rspRoutedTagBounds M r N stride base
  exact honestSourceTagCompleteness_of_effect B M κ L bits C₀ depth modes packetSize data gates reports hFit tag
    hStride rfl (Nat.le_add_right ..) hC₀ hd hdK hGrid hPackets hCompiler
    (rspRoutedTagBounds_bellEffectCorrect M hTag N stride base) σ ε hε hCorrect hDepth hSize

/-- On its encoded setup, the PPT verifier obeys the same rejection bound
against the actual compiled prover with chronological retained outputs. -/
theorem honestSourceRoutedClassicalCompleteness (hS : S.Efficient) (κ L bits C₀ depth : ℕ)
    (modes : List RSPComputationMode)
    (packetSize data gates reports stride : ℕ) (hFit : 11 ≤ data)
    (hStride : scheduleWidth B.toTM2ComputableAux ((sourcePublic packetSize data gates reports hFit).bounds B)
      questionCap ≤ stride)
    (hC₀ : 1 ≤ C₀) (hd : 0 < depth) (hdK : depth ≤ modes.length) (hGrid : modes.length = r * r)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports)
    (hCompiler : SourceCompilerCorrect S f) (hTag : RoutedTagCompilerCorrect tagFn)
    (σ ε : ℝ) (hε : 0 ≤ ε) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : QAlgorithms.Complexity.depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ) :
    let N := rspAttemptCount C₀ modes.length depth
    let p : RSPPublicSetup := ⟨C₀, depth, κ, L, bits, r, modes, sourceCircuit.code,
      rspHonestMessageCap r N packetSize reports⟩
    let B₀ := B.toTM2ComputableAux
    let src := (sourcePublic packetSize data gates reports hFit).bounds B
    let tag := rspRoutedTagBounds M r N stride (src.pipeline.width B₀)
    let d := HonestRSPSchedule.fromSource B₀ tag N src questionCap (by exact le_rfl) hStride rfl (Nat.le_add_right ..)
    let P := d.prover M.toTM2ComputableAux
    ∃ V : ClassicalVerifier, V.IsPPT ∧ V.rounds p.encode = 2 * N + 1 ∧
      V.coinLen p.encode = N * rspAttemptCoinWidth S κ L bits ∧
      V.msgBound p.encode = p.messageCap ∧
      rspFairAverage (fun tape : Qubits (V.coinLen p.encode) =>
        runParty (V.party p.encode (List.ofFn tape)) P (V.rounds p.encode) none) ≤
        Real.exp (-(depth : ℝ) / 8) + Real.exp (-(9 * (modes.length : ℝ) / 8)) +
          N * (ε + 2 * ((2 : ℝ) ^ bits)⁻¹) + (r * r : ℕ) * ε := by
  let N := rspAttemptCount C₀ modes.length depth
  let base := ((sourcePublic packetSize data gates reports hFit).bounds B).pipeline.width B.toTM2ComputableAux
  let tag := rspRoutedTagBounds M r N stride base
  exact honestSourceClassicalCompleteness_of_effect B M hS κ L bits C₀ depth modes packetSize data gates reports
    hFit tag hStride rfl (Nat.le_add_right ..) hC₀ hd hdK hGrid hPackets hCompiler
    (rspRoutedTagBounds_bellEffectCorrect M hTag N stride base) σ ε hε hCorrect hDepth hSize

end

end QSampVerif.HNTest.NativeMeasurement
