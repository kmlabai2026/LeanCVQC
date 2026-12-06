import Theorems.Lem_QSampVerif_NativeMBQCOriginalWeightedSelectedRoster
import Theorems.Lem_QSampVerif_NativeMBQCOriginalTerminalReplayCoordinates
import Theorems.Lem_QSampVerif_NativeAdaptiveResourceCut
import Theorems.Lem_QSampVerif_NativeAdaptivePathJoin

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 13000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)

/-- The binary terminal pad component of the original fixed-raw seed
equivalence used in the weighted selected-output formula. -/
def mbqcOriginalRosterSeedTerminalPads (P : Prover) (plans : List MBQCCopyPlan)
    (S : Type*) [Fintype S] [DecidableEq S] (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (a : Path P start (mbqcPlanEdgeRounds plans)) (seed : Seed plans) :
    (Σ i : Fin plans.length, Fin plans[i].shape.rows) → ZMod 2 × ZMod 2 :=
  let e := mbqcPlanEdgeRounds plans
  let cap := V.msgBound x
  let mode j := plans[j].choice.mode
  let step k := nativePacketProverStep P (start+k)
  let raw := nativePacketLiteralRaw P start (adaptiveRecords P (fun _ => []) start e a [])
  let D := mbqcOriginalRosterCuts plans S cap mode step
  let key := mbqcOriginalRosterTerminalPauliKeyCut plans (k := e) le_rfl hCols
  let K := mbqcOriginalRosterFixedRawKeyTape D raw e 0 e (Nat.zero_add e)
  let opened := K ((mbqcOriginalRosterInputKeysEquiv plans).symm seed.1,
    (mbqcOriginalRosterMaskTapeEquiv plans S cap mode step seed.2).1)
  (key opened.1).1

/-- Replay the two original raw path intervals in their chronological order. -/
theorem adaptiveResourceHistory_appendPath (P : Prover) (next : Transcript → Str) (s a b : ℕ)
    (x : Path P s a) (y : Path P (s+a) b) :
    adaptiveResourceHistory P next s (a+b) (appendPath P s a b x y) [] =
      adaptiveResourceHistory P next (s+a) b y (adaptiveResourceHistory P next s a x []) := by
  let u := zeroState P.n
  have h := congrArg Prod.fst (adaptivePath_appendPath P next s a b x y [] u)
  simp only [adaptivePath_eq_replay] at h
  exact h

/-- On every complete original raw graph and terminal path, the
terminal pads obtained by uniform seed regrouping are the actual binary
pads retained by the verifier on that same path. -/
theorem mbqcOriginalRosterSeed_binaryPads (P : Prover) (plans : List MBQCCopyPlan)
    (S : Type*) [Fintype S] [DecidableEq S] (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (seed : Seed plans) :
    let e := mbqcPlanEdgeRounds plans
    let t := (mbqcOriginalTerminalSizes plans).sum
    let keys := List.ofFn seed.1
    let mask := List.ofFn seed.2
    let next := retainedNext plans keys mask V x
    let path := appendPath P start e t a b
    let tr := adaptiveResourceHistory P next start (e+t) path []
    let actual := mbqcOriginalTerminalReplayKey plans keys mask V x tr
    mbqcOriginalRosterSeedTerminalPads P plans S V x start hCols a seed =
      fun row => ((actual row).1,downgradePhase (actual row).1 (actual row).2) := by
  intro e t keys mask next path tr actual
  let cap := V.msgBound x
  let mode (i : Fin plans.length) := plans[i].choice.mode
  let step k := nativePacketProverStep P (start+k)
  let raw := nativePacketLiteralRaw P start (adaptiveRecords P (fun _ => []) start e a [])
  let D := mbqcOriginalRosterCuts plans S cap mode step
  let key := mbqcOriginalRosterTerminalPauliKeyCut plans (k := e) le_rfl hCols
  let K := mbqcOriginalRosterFixedRawKeyTape D raw e 0 e (Nat.zero_add e)
  let opened := K ((mbqcOriginalRosterInputKeysEquiv plans).symm seed.1,
    (mbqcOriginalRosterMaskTapeEquiv plans S cap mode step seed.2).1)
  let records := adaptiveRecords P next start e a []
  let graph := records.map Prod.snd
  let B := mbqcOriginalRosterReplay plans keys mask V x graph
  have hMode : mode = fun j => (B j).choice.mode := by
    funext j
    exact congrArg MBQCCopyChoice.mode (mbqcOriginalRosterReplay_choice plans keys mask V x graph j).symm
  have hRaw : raw = nativePacketLiteralRaw P start records :=
    nativePacketLiteralRaw_congr P (fun _ => []) next start e a [] []
  have hKeys : (mbqcOriginalRosterInputKeysEquiv plans).symm seed.1 = mbqcOriginalRosterReplayKeys plans 0 B := by
    have h := mbqcOriginalRosterInputKeysEquiv_replay plans keys mask V x graph
    apply (mbqcOriginalRosterInputKeysEquiv plans).injective
    rw [Equiv.apply_symm_apply,h]
    funext i
    rw [List.getD_eq_getElem _ _ (by simpa only [keys,List.length_ofFn] using i.isLt),List.getElem_ofFn]
  have hOpened :
      (key opened.1).1 = fun row => let a := mbqcOriginalTerminalReplayKey plans keys mask V x graph row
        (a.1,downgradePhase a.1 a.2) := by
    let solve (m : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
        (r : ∀ j, Qubits (step j).outW.length) :=
      let d := mbqcOriginalRosterCuts plans S cap m step
      let k := mbqcOriginalRosterFixedRawKeyTape d r e 0 e (Nat.zero_add e)
      let out := k ((mbqcOriginalRosterInputKeysEquiv plans).symm seed.1,
        (mbqcOriginalRosterMaskTapeEquiv plans S cap m step seed.2).1)
      (key out.1).1 = fun row => let a := mbqcOriginalTerminalReplayKey plans keys mask V x graph row
        (a.1,downgradePhase a.1 a.2)
    change solve mode raw
    rw [hMode,hRaw]
    let z := zeroState P.n
    have hGraph := (mbqcOriginalRosterGraphPath_reindexed P plans S keys mask V x start a z hCols).1
    have hGraphHistory : (adaptivePath P next start e a [] z).1 = graph := by
      rw [adaptivePath_eq_replay]
      rfl
    rw [hGraphHistory] at hGraph
    let m := fun j => (B j).choice.mode
    let d := mbqcOriginalRosterCuts plans S cap m step
    let q := mbqcOriginalRosterFixedRawKeyTape d (nativePacketLiteralRaw P start records) e 0 e (Nat.zero_add e)
    let v := q (mbqcOriginalRosterReplayKeys plans 0 B,
      MBQCOriginalCopyChoices.ofFunction (mbqcOriginalRosterReplayMask plans S cap B step) 0 e)
    have hBook : mbqcOriginalRosterTerminalFlatKeys plans (k := e) le_rfl hCols v.1 =
        mbqcOriginalTerminalReplayKey plans keys mask V x graph := hGraph
    have hMask := mbqcOriginalRosterMaskTapeEquiv_replay plans S keys seed.2 V x graph step
    unfold solve
    rw [hKeys,hMask]
    exact mbqcOriginalRosterTerminalPauliKeyCut_of_replay plans hCols v.1 _ hBook
  have hSize : graph.length = e := by simp only [graph,records,List.length_map,adaptiveRecords_length]
  have hWhole : tr = graph++(adaptiveRecords P next (start+e) t b graph).map Prod.snd := by
    change adaptiveResourceHistory P next start (e+t) (appendPath P start e t a b) [] = _
    rw [adaptiveResourceHistory_appendPath]
    rfl
  have hActual : actual = mbqcOriginalTerminalReplayKey plans keys mask V x graph := by
    unfold actual
    rw [hWhole,mbqcOriginalTerminalReplayKey_after_graph plans keys mask V x graph _ hSize.ge]
  rw [hActual]
  exact hOpened

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
