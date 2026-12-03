import Theorems.Lem_QSampVerif_RSPRetainedTagHandoff
import Theorems.Lem_QSampVerif_RSPRecordedMarginal

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing NativeRoundSerializer NativeFixedTranscript NativeEvalProgram HonestSourceEval
open scoped Matrix Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- On each exact tag report and subsequent copy record, replacing the
routed interpreter by its literal Bell branch preserves the ordered
post-copy data and work density. All raw reports stay fixed. -/
theorem rspPublicRoutedSchedule_postCopy_marginal {f g : Str → Str} {r : ℕ} [NeZero r]
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (B : TM2ComputableInPolyTime (id : Str → Str) id g) [∀ k, Fintype (B.tm.Γ k)]
    (params : PublicSource) (hK : 11 ≤ params.circuit.k) (hCompiler : RoutedTagCompilerCorrect f)
    (N : ℕ) (log : RSPAttemptLog) (hCount : log.attempts = N)
    (hKeep : r*r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (copies : List MBQCDimensions) (hCopies : mbqcVertexCount copies ≤ r*r) :
    let A := M.toTM2ComputableAux
    let d := rspPublicRoutedSchedule B M params r N hK
    let hData := rspPublicRoutedSchedule_data_fit B M params r N hK copies hCopies
    let keep : RSPTagVertex r ↪ Fin d.attempts := (rspTagChosenAttempts r log hKeep hb hn).trans (Fin.castLEEmb hCount.le)
    let literal := CanonicalMBQC.honestLiteralTag A d (show d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data from le_rfl) keep
    let base := routedComputationBase A d
    let work := d.tag.width A
    let total := mbqcVertexCount copies
    let E := mbqcSplitPlacement total base work (routedComputationBase_fits A d copies hData) (Nat.le_refl (work+total*7))
    ∀ (ψ : QState work), TagInterpreterReady (d.tag.pipeline.compilerWires A) (fun _ => false) ψ →
      ∀ raw : Str, ∀ records : List (RoundRecord (total+total*7)),
        let real := rawResponse (some (d.tag.step A)) (rspVerifierTagMessage r log) raw ψ
        let direct := rawResponse (some literal) [] raw ψ
        let post (u : QState work) := (records.map (remapRecord E)).foldl replayRecord (appendZeroState u (total*7))
        referenceMarginal E (Matrix.vecMulVec (post real) (star (post real))) =
          referenceMarginal E (Matrix.vecMulVec (post direct) (star (post direct))) := by
  intro A d hData keep literal base work total E ψ hReady raw records real direct post
  have hDataEq := rspPublicRoutedSchedule_tag_marginal M B params hK hCompiler N log hCount hKeep hb hn ψ hReady raw
  let e := dataWire (d.tag.pipeline.layout A)
  let active := wireOffset (d.attempts*d.tag.stride) hData
  have hPost : referenceMarginal e (Matrix.vecMulVec real (star real)) =
      referenceMarginal e (Matrix.vecMulVec direct (star direct)) := hDataEq
  have hScratch := referenceMarginal_appendScratch_congr e active (total*7) real direct hPost
  change referenceMarginal (appendScratchPlacement (active.trans e) (total*7)) _ = _ at hScratch
  rw [routedComputation_dataWire A d copies hData,mbqcSplitPlacement_appendScratch] at hScratch
  change referenceMarginal E (Matrix.vecMulVec (appendZeroState real (total*7)) (star (appendZeroState real (total*7)))) =
    referenceMarginal E (Matrix.vecMulVec (appendZeroState direct (total*7)) (star (appendZeroState direct (total*7)))) at hScratch
  change referenceMarginal E (Matrix.vecMulVec ((records.map (remapRecord E)).foldl replayRecord (appendZeroState real (total*7))) _) =
    referenceMarginal E (Matrix.vecMulVec ((records.map (remapRecord E)).foldl replayRecord (appendZeroState direct (total*7))) _)
  rw [referenceMarginal_replayRecords,referenceMarginal_replayRecords,hScratch]

/-- The original prover's copy paths after the compiled tag round are
exactly the compact paths with their literal raw replies. Consequently the
post-copy reduced density agrees with the direct Bell continuation. -/
theorem rspPublicRoutedSchedule_actualPostCopy_marginal {f g : Str → Str} {r : ℕ} [NeZero r]
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (B : TM2ComputableInPolyTime (id : Str → Str) id g) [∀ k, Fintype (B.tm.Γ k)]
    (params : PublicSource) (hK : 11 ≤ params.circuit.k) (hCompiler : RoutedTagCompilerCorrect f)
    (N : ℕ) (log : RSPAttemptLog) (hCount : log.attempts = N)
    (hKeep : r*r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (copies : List MBQCDimensions) (hCopies : mbqcVertexCount copies ≤ r*r) :
    let A := M.toTM2ComputableAux
    let d := rspPublicRoutedSchedule B M params r N hK
    let hData := rspPublicRoutedSchedule_data_fit B M params r N hK copies hCopies
    let keep : RSPTagVertex r ↪ Fin d.attempts := (rspTagChosenAttempts r log hKeep hb hn).trans (Fin.castLEEmb hCount.le)
    let literal := CanonicalMBQC.honestLiteralTag A d (show d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data from le_rfl) keep
    let base := routedComputationBase A d
    let work := d.tag.width A
    let total := mbqcVertexCount copies
    let E := mbqcSplitPlacement total base work (routedComputationBase_fits A d copies hData) (Nat.le_refl (work+total*7))
    let Q := routedSourceMBQCProver A d copies hData
    let P := compactMBQCProver copies
    ∃ reindex : Path P 0 P.steps.length ≃ Path Q (2*N+1) P.steps.length,
      ∀ (next : Transcript → Str) (past : Transcript) (ψ : QState work),
        TagInterpreterReady (d.tag.pipeline.compilerWires A) (fun _ => false) ψ →
        ∀ (raw : Str) (a : Path P 0 P.steps.length),
          let real := rawResponse (some (d.tag.step A)) (rspVerifierTagMessage r log) raw ψ
          let direct := rawResponse (some literal) [] raw ψ
          let records := adaptiveRecords P next 0 P.steps.length a past
          let physical := adaptivePath Q next (2*N+1) P.steps.length (reindex a) past (appendZeroState real (total*7))
          let expected := (records.map (remapRecord E)).foldl replayRecord (appendZeroState direct (total*7))
          physical.1 = past ++ records.map Prod.snd ∧
          referenceMarginal E (Matrix.vecMulVec physical.2 (star physical.2)) =
            referenceMarginal E (Matrix.vecMulVec expected (star expected)) := by
  intro A d hData keep literal base work total E Q P
  let lift := Fin.castLEEmb (Nat.le_add_right work (total*7))
  let front := (d.sourceSteps A ++ [d.tag.step A]).map (remapStep lift)
  let found := placedTail P E front
  let tail := placedMBQCSteps (n := work+total*7) base work copies (routedComputationBase_fits A d copies hData) le_rfl
  have hQ : found = Q := by
    change (⟨work+total*7,front ++ (remapProver P E).steps⟩ : Prover) = ⟨work+total*7,front ++ (tail.1 ++ tail.2)⟩
    rw [placedMBQCSteps_full_remap base work copies (routedComputationBase_fits A d copies hData) le_rfl]
  have hLen : front.length+0 = 2*N+1 := by
    unfold front
    rw [Nat.add_zero,List.length_map,List.length_append,d.sourceSteps_length A,List.length_singleton]
    rfl
  have reindexMass (R : Prover) (idx : ℕ) (hR : found = R) (hIdx : front.length+0 = idx) :
      ∃ reindex : Path P 0 P.steps.length ≃ Path R idx P.steps.length,
        ∀ next (a : Path P 0 P.steps.length) past,
          HEq (adaptiveRecords R next idx P.steps.length (reindex a) past)
            ((adaptiveRecords P next 0 P.steps.length a past).map (remapRecord E)) := by
    subst R idx
    exact ⟨placedTailPath P E front 0 _,fun next a past =>
      heq_of_eq (placedTailPath_records P E front next 0 _ a past)⟩
  obtain ⟨reindex,hReindex⟩ := reindexMass Q (2*N+1) hQ hLen
  refine ⟨reindex,?_⟩
  intro next past ψ hReady raw a real direct records physical expected
  have hRecords : adaptiveRecords Q next (2*N+1) P.steps.length (reindex a) past = records.map (remapRecord E) :=
    eq_of_heq (hReindex next a past)
  have hPhysical : physical = (past ++ records.map Prod.snd,
      (records.map (remapRecord E)).foldl replayRecord (appendZeroState real (total*7))) := by
    dsimp only [physical]
    rw [adaptivePath_eq_replay,hRecords,List.map_map]
    rfl
  rw [hPhysical]
  exact ⟨rfl,rspPublicRoutedSchedule_postCopy_marginal M B params hK hCompiler N log hCount hKeep hb hn copies hCopies
    ψ hReady raw records⟩

end

end QSampVerif.HNTest.NativeMeasurement
