import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterReindexedTrace
import Theorems.Lem_QSampVerif_NativeMBQCOriginalGraphTerminalPath

set_option autoImplicit false
set_option maxHeartbeats 6900000
set_option maxRecDepth 9980

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev Den (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ
private abbrev Rows (plans : List MBQCCopyPlan) := Σ j : Fin plans.length, Fin plans[j].shape.rows

/-- Fix the original terminal operator at its complete public graph
transcript and public downgrade corrections. -/
def mbqcOriginalRosterTerminalOperator (P : Prover) (plans : List MBQCCopyPlan) (S : Type*)
    [Fintype S] [DecidableEq S] (cap start : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (raw : ∀ k, Qubits (nativePacketProverStep P (start+k)).outW.length)
    (tail : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (angles : MBQCOriginalCopyChoices (fun k =>
      (mbqcOriginalRosterCuts plans S cap mode (fun j => nativePacketProverStep P (start+j)) k).Angle)
      0 (mbqcPlanEdgeRounds plans)) (τ : Rows plans → ZMod 4) : Den P.n :=
  let e := mbqcPlanEdgeRounds plans
  let t := (mbqcOriginalTerminalSizes plans).sum
  let step k := nativePacketProverStep P (start+k)
  let D := mbqcOriginalRosterCuts plans S cap mode step
  let default := mbqcOriginalRosterCuts_defaultAngle plans S cap mode step
  let angle := mbqcOriginalRosterAngles D default 0 e angles
  let past := List.ofFn (fun j : Fin e => ((D j.val).message (angle j.val),List.ofFn (raw j.val)))
  let send (tr : Transcript) := mbqcOriginalTerminalSend plans τ (tr.length-past.length)
  adaptivePathKraus P send (start+e) t tail past

/-- The terminal reader depends only on the original public angle
word, complete original raw replies, and the terminal long-key book. -/
def mbqcOriginalRosterTerminalRead (P : Prover) (plans : List MBQCCopyPlan) (S : Type*)
    [Fintype S] [DecidableEq S] (cap start : ℕ) (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (raw : ∀ k, Qubits (nativePacketProverStep P (start+k)).outW.length)
    (tail : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (keys : MBQCOriginalRosterKeys plans (mbqcPlanEdgeRounds plans))
    (angles : MBQCOriginalCopyChoices (fun k =>
      (mbqcOriginalRosterCuts plans S cap mode (fun j => nativePacketProverStep P (start+j)) k).Angle)
      0 (mbqcPlanEdgeRounds plans)) : Den P.n →ₗ[ℂ] Den P.n :=
  let q := mbqcOriginalRosterTerminalFlatKeys plans le_rfl hCols keys
  let τ (row : Rows plans) := downgradeCommand (q row).1 (q row).2
  physicalConjugation (mbqcOriginalRosterTerminalOperator P plans S cap start mode raw tail angles τ)

/-- The reindexed graph and terminal reader implement the same whole
original accepted preparation branch, on each complete original raw
prover path, before any private average. -/
theorem mbqcOriginalRosterGraphTerminal_reindexed (P : Prover) (plans : List MBQCCopyPlan)
    (S : Type*) [Fintype S] [DecidableEq S] (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum) (ψ : QState P.n) :
    let e := mbqcPlanEdgeRounds plans
    let t := (mbqcOriginalTerminalSizes plans).sum
    let next := retainedNext plans keys mask V x
    let records := adaptiveRecords P next start e a []
    let tr := records.map Prod.snd
    let step k := nativePacketProverStep P (start+k)
    let raw := nativePacketLiteralRaw P start records
    let B := mbqcOriginalRosterReplay plans keys mask V x tr
    let cap := V.msgBound x
    let mode j := (B j).choice.mode
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let maskAt := mbqcOriginalRosterReplayMask plans S cap B step
    let E := mbqcOriginalRosterFixedRawKeyTape D raw e 0 e (Nat.zero_add e)
    let y := E (mbqcOriginalRosterReplayKeys plans 0 B,MBQCOriginalCopyChoices.ofFunction maskAt 0 e)
    let default := mbqcOriginalRosterCuts_defaultAngle plans S cap mode step
    let angle := mbqcOriginalRosterAngles D default 0 e y.2.1
    let leaf := adaptivePath P next start (e+t) (appendPath P start e t a b) [] ψ
    mbqcOriginalRosterTerminalRead P plans S cap start hCols mode raw b y.1 y.2.1
      (nativePacketPhysicalSuffix m step (fun j => (D j).message (angle j)) raw
        (fun j => (D j).select) (fun j => (D j).accept) 0 e y.2.2 (amplitudeDensity ψ)) =
      if validateCopies plans 0 keys mask V x leaf.1 = true then amplitudeDensity leaf.2 else 0 := by
  intro e t next records tr step raw B cap mode D m maskAt E y default angle leaf
  let graph := adaptivePath P next start e a [] ψ
  let past := List.ofFn (fun j : Fin e => ((D j.val).message (angle j.val),List.ofFn (raw j.val)))
  have hTerminal := mbqcOriginalGraphTerminalPath_accepted P plans keys mask V x start hCols a b ψ
  have hReindex := mbqcOriginalRosterGraphPath_reindexed P plans S keys mask V x start a ψ hCols
  have hKeys : mbqcOriginalRosterTerminalFlatKeys plans le_rfl hCols y.1 =
      mbqcOriginalTerminalReplayKey plans keys mask V x graph.1 := hReindex.1
  have hTrace : tr = past := mbqcOriginalRosterGraphReindexed_publicTrace P plans S keys mask V x start a
  have hGraph : graph.1 = tr := by
    simpa only [List.nil_append] using congrArg Prod.fst (adaptivePath_eq_replay P next start e a [] ψ)
  have hPast : past = graph.1 := (hGraph.trans hTrace).symm
  let flow := nativePacketPhysicalSuffix m step (fun j => (D j).message (angle j)) raw
    (fun j => (D j).select) (fun j => (D j).accept) 0 e y.2.2 (amplitudeDensity ψ)
  let old := mbqcOriginalRosterTerminalFlatKeys plans le_rfl hCols y.1
  let send (q : Rows plans → Key) (init tr : Transcript) :=
    mbqcOriginalTerminalSend plans (fun row => downgradeCommand (q row).1 (q row).2) (tr.length-init.length)
  change physicalConjugation (adaptivePathKraus P (send old past) (start+e) t b past) flow = _
  have hFlow : flow = if validateCopies plans 0 keys mask V x graph.1 = true then amplitudeDensity graph.2 else 0 := hReindex.2
  rw [hFlow,hPast,show old = _ from hKeys]
  exact hTerminal

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
