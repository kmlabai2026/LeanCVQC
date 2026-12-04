import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterFinalCheck
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalDensity
import Theorems.Lem_QSampVerif_NativeAdaptivePathJoin

set_option autoImplicit false
set_option maxHeartbeats 6350000
set_option maxRecDepth 9900

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord Distillation CCZInjection
open scoped Matrix Classical

private abbrev Rows (plans : List MBQCCopyPlan) := Σ j : Fin plans.length, Fin plans[j].shape.rows

/-- For each complete original graph path and terminal reply tape,
the public terminal read is a linear map on the actual accepted graph
density. This uses exactly the completed graph keys and transcript. -/
theorem mbqcOriginalGraphTerminalPath_accepted (P : Prover) (plans : List MBQCCopyPlan) (keys : List Key)
    (mask : Str) (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum) (ψ : QState P.n) :
    let e := mbqcPlanEdgeRounds plans
    let t := (mbqcOriginalTerminalSizes plans).sum
    let next := retainedNext plans keys mask V x
    let graph := adaptivePath P next start e a [] ψ
    let q := mbqcOriginalTerminalReplayKey plans keys mask V x graph.1
    let τ (row : Rows plans) := downgradeCommand (q row).1 (q row).2
    let send (tr : Transcript) := mbqcOriginalTerminalSend plans τ (tr.length-graph.1.length)
    let K := adaptivePathKraus P send (start+e) t b graph.1
    let leaf := adaptivePath P next start (e+t) (appendPath P start e t a b) [] ψ
    physicalConjugation K (if validateCopies plans 0 keys mask V x graph.1 = true then amplitudeDensity graph.2 else 0) =
      if validateCopies plans 0 keys mask V x leaf.1 = true then amplitudeDensity leaf.2 else 0 := by
  intro e t next graph q τ send K leaf
  have hLen : graph.1.length = e := by
    have hTrace := congrArg Prod.fst (adaptivePath_eq_replay P next start e a [] ψ)
    change graph.1 = [] ++ (adaptiveRecords P next start e a []).map Prod.snd at hTrace
    rw [hTrace,List.nil_append,List.length_map,adaptiveRecords_length]
  have hStage : leaf = adaptivePath P next (start+e) t b graph.1 graph.2 :=
    adaptivePath_appendPath P next start e t a b [] ψ
  have hTail := retainedNext_terminal_path P plans keys mask V x graph.1 hLen hCols (start+e) b graph.2
  have hState : leaf.2 = K *ᵥ graph.2 := by
    rw [hStage]
    exact (congrArg Prod.snd hTail).trans (adaptivePathKraus_apply P send (start+e) t b graph.1 graph.2).symm
  have hTrace := congrArg Prod.fst (adaptivePath_eq_replay P next (start+e) t b graph.1 graph.2)
  have hAccept : validateCopies plans 0 keys mask V x leaf.1 = validateCopies plans 0 keys mask V x graph.1 := by
    rw [hStage,hTrace]
    exact validateCopies_append_after_graph plans keys mask V x graph.1 _ hLen.ge
  rw [hAccept]
  by_cases h : validateCopies plans 0 keys mask V x graph.1 = true
  · simp only [if_pos h,hState,amplitudeDensity,physicalConjugation_dyad]
  · simp only [if_neg h,map_zero]

end QSampVerif.HNTest.RSPMBQCSharedReplay
