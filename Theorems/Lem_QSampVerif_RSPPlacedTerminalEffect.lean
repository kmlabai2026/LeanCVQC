import Theorems.Lem_QSampVerif_NativeAdaptiveTerminalEffect
import Theorems.Lem_QSampVerif_RSPRecordedMarginal
import Theorems.Lem_QSampVerif_RSPReferenceEffect

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript IndependentEnsembleHybrid
open scoped Matrix Classical

noncomputable section

private theorem adaptivePathKraus_eq_records (P : Prover) (next : Transcript → Str) (i k : ℕ)
    (a : Path P i k) (past : Transcript) :
    adaptivePathKraus P next i k a past = recordedPathOperator (adaptiveRecords P next i k a past) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  rw [adaptivePathKraus_apply,recordedPathOperator_mulVec,adaptivePath_eq_replay]

/-- An arbitrary terminal effect after a native placed path sees
exactly the same chronological compact report instrument on the
reduced input, even when the original prefix included entangled
spectators. -/
theorem adaptiveTerminalEffect_placedTail_marginal {m : ℕ}
    (P : Prover) (e : Fin P.n ↪ Fin m) (front : List (RoundStep m))
    (next : Transcript → Str) (finish : Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (i k : ℕ) (prior : Transcript) (ψ : QState m) :
    (quad (adaptiveTerminalEffect (placedTail P e front) next (fun tr => liftReferenceEffect e (finish tr))
      (front.length+i) k prior) ψ).re =
    (adaptiveTerminalEffect P next finish i k prior * referenceMarginal e (Matrix.vecMulVec ψ (star ψ))).trace.re := by
  let Q := placedTail P e front
  let E := placedTailPath P e front i k
  let D := referenceMarginal e (Matrix.vecMulVec ψ (star ψ))
  let g (b : Path Q (front.length+i) k) :=
    let post := adaptivePath Q next (front.length+i) k b prior ψ
    quad (liftReferenceEffect e (finish post.1)) post.2
  rw [adaptiveTerminalEffect_quad]
  change (∑ b, g b).re = _
  rw [← Equiv.sum_comp E g]
  unfold adaptiveTerminalEffect
  simp only [Finset.sum_mul,Matrix.trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  let records := adaptiveRecords P next i k a prior
  let K := recordedPathOperator records
  have hRecords : adaptiveRecords Q next (front.length+i) k (E a) prior = records.map (remapRecord e) :=
    placedTailPath_records P e front next i k a prior
  have hPost : adaptivePath Q next (front.length+i) k (E a) prior ψ =
      (prior ++ records.map Prod.snd,(records.map (remapRecord e)).foldl replayRecord ψ) := by
    rw [adaptivePath_eq_replay,hRecords]
    simp only [List.map_map,Function.comp_def,remapRecord]
  dsimp only [g]
  rw [hPost,quad_liftReferenceEffect,referenceMarginal_replayRecords,adaptivePathKraus_eq_records]
  change (finish (prior ++ records.map Prod.snd) * (K * D * Kᴴ)).trace.re =
    (Kᴴ * finish (prior ++ records.map Prod.snd) * K * D).trace.re
  rw [← Matrix.mul_assoc,Matrix.trace_mul_comm _ Kᴴ]
  simp only [Matrix.mul_assoc]

end

end QSampVerif.HNTest.NativeMeasurement
