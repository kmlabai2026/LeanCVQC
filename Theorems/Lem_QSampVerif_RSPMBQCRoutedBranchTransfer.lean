import Theorems.Lem_QSampVerif_RSPMBQCRetainedController
import Theorems.Lem_QSampVerif_RSPRetainedDataMarginal
import Theorems.Lem_QSampVerif_RSPRetainedRoutePlacement
import Theorems.Lem_QSampVerif_RSPHonestMBQCProver

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeRoundSerializer
open NativeEvalProgram HonestSourceEval BoundedStackExecution Turing
open scoped Matrix Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- The placed first-round report and the fresh workspace lift commute
for each literal reply, including arbitrary words of the wrong length. -/
theorem rawResponse_appendZero {n : ℕ} (scratch : ℕ) (step : RoundStep n) (msg raw : Str) (ψ : QState n) :
    let e := Fin.castLEEmb (Nat.le_add_right n scratch)
    rawResponse (some (remapStep e step)) msg raw (appendZeroState ψ scratch) =
      appendZeroState (rawResponse (some step) msg raw ψ) scratch := by
  intro e
  let target := remapStep e step
  by_cases hLen : raw.length = step.outW.length
  · let a : Qubits step.outW.length := fun j => raw.get ⟨j.val,by rw [hLen]; exact j.isLt⟩
    let b : Outcome (some target) := outcomeRemap e step a
    have hWord : List.ofFn a = raw := by
      apply List.ext_getElem
      · rw [List.length_ofFn,hLen]
      · intro i hi hj
        simp only [a,List.getElem_ofFn,List.get_eq_getElem]
    have hB : reply (some target) b = raw := (outcomeRemap_word e step a).trans hWord
    have hA : reply (some step) a = raw := hWord
    have hBR := rawResponse_reply (some target) msg b (appendZeroState ψ scratch)
    have hAR := rawResponse_reply (some step) msg a ψ
    rw [hB] at hBR
    rw [hA] at hAR
    exact hBR.trans ((remapStep_reply_appendZero scratch step msg a ψ).trans
      (congrArg (fun v => appendZeroState v scratch) hAR).symm)
  · have hBase (u : Qubits n) : step.outW.map u ≠ raw := fun he => hLen (by simpa only [List.length_map] using (congrArg List.length he).symm)
    have hTarget (u : Qubits (n+scratch)) : target.outW.map u ≠ raw := fun he => hLen (by
      simpa only [target,remapStep,List.length_map] using (congrArg List.length he).symm)
    funext u
    change rawResponse (some target) msg raw (appendZeroState ψ scratch) u = _
    simp only [rawResponse,appendZeroState,if_neg (hBase _),if_neg (hTarget u),zero_mul]

/-- Equality of the post-tag data marginals persists after selecting the
active computation prefix and supplying the fresh MBQC workspace. -/
theorem referenceMarginal_appendScratch_congr {n m k : ℕ} (data : Fin m ↪ Fin n) (active : Fin k ↪ Fin m)
    (scratch : ℕ) (real ideal : QState n)
    (h : referenceMarginal data (Matrix.vecMulVec real (star real)) =
      referenceMarginal data (Matrix.vecMulVec ideal (star ideal))) :
    let placed := appendScratchPlacement (active.trans data) scratch
    let φ := appendZeroState real scratch
    let ψ := appendZeroState ideal scratch
    referenceMarginal placed (Matrix.vecMulVec φ (star φ)) = referenceMarginal placed (Matrix.vecMulVec ψ (star ψ)) := by
  dsimp only
  rw [referenceMarginal_appendZero,referenceMarginal_appendZero,← referenceMarginal_trans data active,
    ← referenceMarginal_trans data active,h]

/-- The continuation on the actual interpreter branch has the same
Born mass as the continuation on the corresponding literal routed
branch, for any adaptive controller and any initial source vector. -/
theorem placedAfterTag_equalDataMarginal {n m : ℕ} (data : Fin m ↪ Fin n) (base : ℕ) (copies : List MBQCDimensions)
    (active : Fin (mbqcVertexCount copies) ↪ Fin m) (fit : base+mbqcVertexCount copies ≤ n)
    (hPlacement : active.trans data = wireOffset base fit)
    (real literal : QState n)
    (hPostTag : referenceMarginal data (Matrix.vecMulVec real (star real)) =
      referenceMarginal data (Matrix.vecMulVec literal (star literal)))
    (front : List (RoundStep (n+mbqcVertexCount copies*7))) (next : Transcript → Str)
    (accept : Transcript → Bool) (k : ℕ) (tr : Transcript) :
    let scratch := mbqcVertexCount copies*7
    let width := n+scratch
    let tail := placedMBQCSteps (n := width) base n copies fit (Nat.le_refl width)
    let P := ⟨width,front ++ (tail.1 ++ tail.2)⟩
    runFrom (party next accept) P (some [true]) front.length k tr (appendZeroState real scratch) =
      runFrom (party next accept) P (some [true]) front.length k tr (appendZeroState literal scratch) := by
  intro scratch width tail P
  have h := referenceMarginal_appendScratch_congr data active scratch real literal hPostTag
  change referenceMarginal (appendScratchPlacement (active.trans data) scratch) _ = _ at h
  rw [hPlacement,mbqcSplitPlacement_appendScratch] at h
  have hReal := runFrom_placedMBQC_marginal_after_prefix base n copies fit (Nat.le_refl width) front next accept k tr
    (appendZeroState real scratch)
  have hLiteral := runFrom_placedMBQC_marginal_after_prefix base n copies fit (Nat.le_refl width) front next accept k tr
    (appendZeroState literal scratch)
  exact hReal.trans ((congrArg (fun D => ((adaptiveEffect (compactMBQCProver copies) next accept 0 k tr) * D).trace.re) h).trans hLiteral.symm)

private theorem acceptance_first_step {n : ℕ} (first : RoundStep n) (rest : List (RoundStep n))
    (next : Transcript → Str) (accept : Transcript → Bool) (k : ℕ) (tr : Transcript) (ψ : QState n) :
    let P := ⟨n,first :: rest⟩
    runFrom (party next accept) P (some [true]) 0 (k+1) tr ψ =
      ∑ a : Qubits first.outW.length,
        runFrom (party next accept) P (some [true]) 1 k (tr ++ [(next tr,List.ofFn a)])
          (project first.outW a (runLayered first.circ (loadX first.inW (padEnc (next tr)) ψ))) := by
  have hCoin (x : ℝ) : (∑ _ : Qubits 0, x) = x := by simp
  simp only [runFrom,party,pow_zero,inv_one,one_mul,List.getElem?_cons_zero]
  exact hCoin _

/-- Two physical tag rounds followed by the same native copy schedule
have identical total acceptance when their ordered raw-report branches
induce the same continuation on the active data marginal. -/
theorem runFrom_tag_congr_branches {n : ℕ} (first second : RoundStep n)
    (hReport : first.outW.length = second.outW.length) (rest : List (RoundStep n))
    (A B : Transcript → Str) (okA okB : Transcript → Bool) (p q : Transcript) (k : ℕ) (ψ : QState n)
    (hTail : ∀ a : Qubits first.outW.length,
      let b : Qubits second.outW.length := a ∘ Fin.cast hReport.symm
      let φ := project first.outW a (runLayered first.circ (loadX first.inW (padEnc (A p)) ψ))
      let χ := project second.outW b (runLayered second.circ (loadX second.inW (padEnc (B q)) ψ))
      runFrom (party A okA) ⟨n,first :: rest⟩ (some [true]) 1 k (p ++ [(A p,List.ofFn a)]) φ =
        runFrom (party B okB) ⟨n,second :: rest⟩ (some [true]) 1 k (q ++ [(B q,List.ofFn a)]) χ) :
    runFrom (party A okA) ⟨n,first :: rest⟩ (some [true]) 0 (k+1) p ψ =
      runFrom (party B okB) ⟨n,second :: rest⟩ (some [true]) 0 (k+1) q ψ := by
  rw [acceptance_first_step,acceptance_first_step]
  let e := Equiv.arrowCongr (finCongr hReport) (Equiv.refl Bool)
  let f (b : Qubits second.outW.length) := runFrom (party B okB) ⟨n,second :: rest⟩ (some [true]) 1 k
    (q ++ [(B q,List.ofFn b)]) (project second.outW b (runLayered second.circ (loadX second.inW (padEnc (B q)) ψ)))
  have hReindex : (∑ b, f b) = ∑ a, f (e a) := (e.sum_comp f).symm
  rw [hReindex]
  apply Finset.sum_congr rfl
  intro a _
  have hWord : List.ofFn (e a) = List.ofFn a := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using hReport.symm
    · intro i hi hj
      simp only [List.getElem_ofFn]
      rfl
  change _ = f (e a)
  change _ = runFrom (party B okB) ⟨n,second :: rest⟩ (some [true]) 1 k (q ++ [(B q,List.ofFn (e a))])
    (project second.outW (e a) (runLayered second.circ (loadX second.inW (padEnc (B q)) ψ)))
  rw [hWord]
  exact hTail a

/-- The actual routed interpreter report can feed the placed continuation
using the corresponding literal native Bell/SWAP projection. This keeps
the original arbitrary incoming quantum state and every raw report. -/
theorem rspRoutedTagBounds_afterMBQC_eq_literal {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    {r : ℕ} [NeZero r] (stride : ℕ) (hCompiler : RoutedTagCompilerCorrect f)
    (base : ℕ) (log : RSPAttemptLog) (hStride : base+9 ≤ stride)
    (hKeep : r*r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup) (copies : List MBQCDimensions) (data : ℕ) :
    let A := M.toTM2ComputableAux
    let d := rspRoutedTagBounds M r log.attempts stride base
    let E := rspRoutedTagEvalOnLog M r stride base log hStride hKeep hb hn
    let e := dataWire (d.pipeline.layout A)
    let m := mbqcVertexCount copies
    let W := d.pipeline.compilerWires A
    ∀ (active : Fin m ↪ Fin d.pipeline.data) (fit : data+m ≤ d.width A),
    active.trans e = wireOffset data fit →
    ∀ (front : List (RoundStep (d.width A+m*7))) (next : Transcript → Str) (accept : Transcript → Bool)
      (k : ℕ) (tr : Transcript) (ψ : QState (d.width A)), TagInterpreterReady W (fun _ => false) ψ →
    ∀ report : Qubits (d.step A).outW.length,
      let reply : Qubits d.pipeline.reports := fun j => report (Fin.cast List.length_ofFn.symm j)
      let real := project (d.step A).outW report
        (runLayered (d.step A).circ (loadX (d.step A).inW (padEnc (rspVerifierTagMessage r log)) ψ))
      let literal : QState (d.width A) := fun y =>
        if E.outW.map (y ∘ e) = List.ofFn reply then runLayered (Steane.embedCircuit e E.circ) ψ y else 0
      let tail := placedMBQCSteps (n := d.width A+m*7) data (d.width A) copies fit (Nat.le_refl _)
      let P := ⟨d.width A+m*7,front ++ (tail.1 ++ tail.2)⟩
      runFrom (party next accept) P (some [true]) front.length k tr (appendZeroState real (m*7)) =
        runFrom (party next accept) P (some [true]) front.length k tr (appendZeroState literal (m*7)) := by
  intro A d E e m W active fit hActive front next accept k tr ψ hReady report reply real literal tail P
  exact placedAfterTag_equalDataMarginal e data copies active fit hActive real literal
    (rspRoutedTagBounds_reply_marginal M stride hCompiler base log hStride hKeep hb hn ψ hReady report)
    front next accept k tr

/-- The active computation prefix of the interpreter data is exactly
the physical interval used by the concrete honest placed prover. -/
theorem routedComputation_dataWire {r : ℕ} (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
    (d : HonestRSPSchedule r) (copies : List MBQCDimensions)
    (hData : d.attempts*d.tag.stride+mbqcVertexCount copies ≤ d.tag.pipeline.data) :
    (wireOffset (d.attempts*d.tag.stride) hData).trans (dataWire (d.tag.pipeline.layout A)) =
      wireOffset (routedComputationBase A d) (routedComputationBase_fits A d copies hData) := by
  apply Function.Embedding.ext
  intro i
  apply Fin.ext
  change d.tag.pipeline.compilerWidth A+(d.attempts*d.tag.stride+i.val) =
    d.tag.pipeline.compilerWidth A+d.attempts*d.tag.stride+i.val
  exact (Nat.add_assoc ..).symm

end

end QSampVerif.HNTest.NativeMeasurement
