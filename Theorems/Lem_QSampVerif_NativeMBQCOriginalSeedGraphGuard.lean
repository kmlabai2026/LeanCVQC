import Theorems.Lem_QSampVerif_NativeMBQCOriginalSeedBinaryPads
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterFinalCheck

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12900
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)

private theorem packetPasses_congr {n : ℕ} {m : ℕ → ℕ} (left right : NativePacketReadPath n m)
    (step : ∀ j (q : NativeMeasuredWord (m j)), left.select j (left.raw j)+q ∈ left.accept j ↔
      right.select j (right.raw j)+q ∈ right.accept j) (k h : ℕ) (p : FutureUseMasks m k h) :
    left.passes k h p ↔ right.passes k h p := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    obtain ⟨q,t⟩ := p
    exact and_congr (step k q.1) (ih (k+1) t)

/-- The original graph guard depends only on the measured pad tape
under the fixed-raw seed equivalence. The terminal key book can be
chosen independently of the strict graph guard. -/
theorem mbqcOriginalRosterSeedGraphGuard (P : Prover) (plans : List MBQCCopyPlan) (S : Type*)
    [Fintype S] [DecidableEq S] (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (a : Path P start (mbqcPlanEdgeRounds plans)) (seed : Seed plans) :
    let e := mbqcPlanEdgeRounds plans
    let cap := V.msgBound x
    let mode j := plans[j].choice.mode
    let step k := nativePacketProverStep P (start+k)
    let raw := nativePacketLiteralRaw P start (adaptiveRecords P (fun _ => []) start e a [])
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let q := mbqcOriginalRosterFixedRawKeyTape D raw e 0 e (Nat.zero_add e)
    let opened := q ((mbqcOriginalRosterInputKeysEquiv plans).symm seed.1,
      (mbqcOriginalRosterMaskTapeEquiv plans S cap mode step seed.2).1)
    let keys := List.ofFn seed.1
    let mask := List.ofFn seed.2
    let next := retainedNext plans keys mask V x
    let graph := adaptiveResourceHistory P next start e a []
    let path : NativePacketReadPath P.n (fun j => (D j).width) :=
      ⟨step,fun _ => [],raw,fun j => (D j).select,fun j => (D j).accept⟩
    validateCopies plans 0 keys mask V x graph = true ↔ path.passes 0 e opened.2.2 := by
  intro e cap mode step raw D q opened keys mask next graph path
  let rawRecords := adaptiveRecords P next start e a []
  let tr := rawRecords.map Prod.snd
  let replay := mbqcOriginalRosterReplay plans keys mask V x tr
  let rawActual := nativePacketLiteralRaw P start rawRecords
  let modeActual (j : Fin plans.length) := (replay j).choice.mode
  have hTr : tr.length = e := by simp only [tr,rawRecords,List.length_map,adaptiveRecords_length]
  have hRecord (k : ℕ) (hk : k < e) : ∃ msg, tr[k]? = some (msg,List.ofFn (rawActual k)) :=
    mbqcOriginalRosterPath_reply_at P next start e a k hk
  have hMode : mode = modeActual := by
    funext j
    exact congrArg MBQCCopyChoice.mode (mbqcOriginalRosterReplay_choice plans keys mask V x tr j).symm
  have hRaw : raw = rawActual := nativePacketLiteralRaw_congr P (fun _ => []) next start e a [] []
  have hInput : (mbqcOriginalRosterInputKeysEquiv plans).symm seed.1 = mbqcOriginalRosterReplayKeys plans 0 replay := by
    have h := mbqcOriginalRosterInputKeysEquiv_replay plans keys mask V x tr
    apply (mbqcOriginalRosterInputKeysEquiv plans).injective
    rw [Equiv.apply_symm_apply,h]
    funext i
    rw [List.getD_eq_getElem _ _ (by simpa only [keys,List.length_ofFn] using i.isLt),List.getElem_ofFn]
  let prop (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (raw : ∀ j, Qubits (step j).outW.length) :=
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let q := mbqcOriginalRosterFixedRawKeyTape D raw e 0 e (Nat.zero_add e)
    let out := q ((mbqcOriginalRosterInputKeysEquiv plans).symm seed.1,
      (mbqcOriginalRosterMaskTapeEquiv plans S cap mode step seed.2).1)
    let R : NativePacketReadPath P.n (fun j => (D j).width) :=
      ⟨step,fun _ => [],raw,fun j => (D j).select,fun j => (D j).accept⟩
    validateCopies plans 0 keys mask V x tr = true ↔ R.passes 0 e out.2.2
  change prop mode raw
  rw [hMode,hRaw]
  unfold prop
  let path := mbqcOriginalRosterGraphReadPath plans S keys mask V x tr step rawActual
  let decoded := mbqcOriginalRosterGraphReadRecords plans S keys mask V x tr step rawActual
  let passTape := MBQCOriginalCopyChoices.padTape (fun j => (decoded j).2) 0 e
  let oldMask := MBQCOriginalCopyChoices.ofFunction (mbqcOriginalRosterReplayMask plans S cap replay step) 0 e
  have hMask : (mbqcOriginalRosterMaskTapeEquiv plans S cap modeActual step seed.2).1 = oldMask :=
    mbqcOriginalRosterMaskTapeEquiv_replay plans S keys seed.2 V x tr step
  have hRead := (mbqcOriginalRosterGraphRead_exact plans S keys mask V x tr step rawActual hTr.ge hRecord).2
  have hTape := congrArg (fun y => y.2.2)
    (mbqcOriginalRosterFixedRawKeyTape_replay_records_at (S := S) plans cap replay
      (mbqcOriginalRosterReplay_rows plans keys mask V x tr) step rawActual e 0 e (Nat.zero_add e) le_rfl
      (fun j hj _ _ row col hEdge => by
        obtain ⟨msg,hAt⟩ := hRecord j hj
        exact mbqcOriginalRosterReplay_report plans keys mask V x tr hj row col msg (rawActual j) hAt hEdge))
  rw [hInput,hMask]
  dsimp only
  rw [hTape]
  let d := mbqcOriginalRosterCuts plans S cap modeActual step
  let test : NativePacketReadPath P.n (fun j => (d j).width) :=
    ⟨step,fun _ => [],rawActual,fun j => (d j).select,fun j => (d j).accept⟩
  change validateCopies plans 0 keys mask V x tr = true ↔ test.passes 0 e passTape
  exact hRead.symm.trans (packetPasses_congr path test (fun _ _ => Iff.rfl) 0 e passTape)

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
