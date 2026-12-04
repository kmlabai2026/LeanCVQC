import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCutReplay
import Theorems.Lem_QSampVerif_NativePacketLiteralRecordedPath

set_option autoImplicit false
set_option maxHeartbeats 6650000
set_option maxRecDepth 9950

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord CCZInjection Distillation
open scoped Classical Matrix

noncomputable section

private def passedTapedRead {n : ℕ} {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (p : ∀ j, NativeMeasuredWord (m j) × NativeMeasuredWord (m j)) (j : ℕ) : Prop :=
  R.select j (R.raw j) + (p j).1 ∈ R.accept j

private theorem passes_padTape {n : ℕ} {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (p : ∀ j, NativeMeasuredWord (m j) × NativeMeasuredWord (m j)) (k h : ℕ) :
    R.passes k h (MBQCOriginalCopyChoices.padTape p k h) ↔ ∀ j, k ≤ j → j < k+h → passedTapedRead R p j := by
  induction h generalizing k with
  | zero =>
    constructor
    · intro _ j hj hJ
      omega
    · intro _
      trivial
  | succ h ih =>
    change (passedTapedRead R p k ∧ R.passes (k+1) h (MBQCOriginalCopyChoices.padTape p (k+1) h)) ↔ _
    rw [ih]
    constructor
    · rintro ⟨hHere,hTail⟩ j hj hJ
      obtain rfl | hAfter := eq_or_lt_of_le hj
      · exact hHere
      · exact hTail j (by omega) (by omega)
    · intro hAll
      exact ⟨hAll k le_rfl (by omega),fun j hj hJ => hAll j (by omega) (by omega)⟩

/-- The finite public angle tape reads back its original angle at
each clock in the graph interval. -/
theorem mbqcOriginalRosterAngles_ofFunction {n : ℕ} {plans : List MBQCCopyPlan} {S : Type*}
    {step : ℕ → RoundStep n} (D : ∀ j, MBQCOriginalRosterCut plans S j (step j))
    (default angle : ∀ j, (D j).Angle) (k h j : ℕ) (hk : k ≤ j) (hj : j < k+h) :
    mbqcOriginalRosterAngles D default k h (MBQCOriginalCopyChoices.ofFunction angle k h) j = angle j := by
  induction h generalizing k with
  | zero => omega
  | succ h ih =>
    obtain rfl | hAfter := eq_or_lt_of_le hk
    · simp only [MBQCOriginalCopyChoices.ofFunction,mbqcOriginalRosterAngles]
      rfl
    · simp only [MBQCOriginalCopyChoices.ofFunction,mbqcOriginalRosterAngles,dif_neg hAfter.ne]
      exact ih (k+1) (by omega) (by omega)

private abbrev graphCuts {n : ℕ} (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (keys : List Key) (mask : Str) (V : ClassicalVerifier) (x : Str) (tr : Transcript) (step : ℕ → RoundStep n) :=
  mbqcOriginalRosterCuts plans S (V.msgBound x) (fun j => (mbqcOriginalRosterReplay plans keys mask V x tr j).choice.mode) step

/-- At each original graph clock retain both the sent phase and the
measured Pauli pad on its actual original raw reply. -/
def mbqcOriginalRosterGraphReadRecords {n : ℕ} (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (keys : List Key) (mask : Str) (V : ClassicalVerifier) (x : Str) (tr : Transcript)
    (step : ℕ → RoundStep n) (raw : ∀ k, Qubits (step k).outW.length) (k : ℕ) :
    let D := graphCuts plans S keys mask V x tr step
    (D k).Angle × (NativeMeasuredWord (D k).width × NativeMeasuredWord (D k).width) :=
  let B := mbqcOriginalRosterReplay plans keys mask V x tr
  let D := graphCuts plans S keys mask V x tr step
  let M := mbqcOriginalRosterReplayMask plans S (V.msgBound x) B step k
  ((D k).keys (raw k) (mbqcOriginalRosterReplayKeys plans k B,M)).2

/-- The chronological whole-register graph read path determined by the
literal verifier replay and the entire original prover reply words. -/
def mbqcOriginalRosterGraphReadPath {n : ℕ} (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (keys : List Key) (mask : Str) (V : ClassicalVerifier) (x : Str) (tr : Transcript)
    (step : ℕ → RoundStep n) (raw : ∀ k, Qubits (step k).outW.length) :
    NativePacketReadPath n (fun k => (graphCuts plans S keys mask V x tr step k).width) :=
  let D := graphCuts plans S keys mask V x tr step
  let v := mbqcOriginalRosterGraphReadRecords plans S keys mask V x tr step raw
  ⟨step,fun k => (D k).message (v k).1,raw,fun k => (D k).select,fun k => (D k).accept⟩

/-- The complete graph read path and original retained verifier have
the same causal sends and accept exactly the same native histories. -/
theorem mbqcOriginalRosterGraphRead_exact {n : ℕ} (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (keys : List Key) (mask : Str) (V : ClassicalVerifier) (x : Str) (tr : Transcript)
    (step : ℕ → RoundStep n) (raw : ∀ k, Qubits (step k).outW.length)
    (hTime : mbqcPlanEdgeRounds plans ≤ tr.length)
    (hRecord : ∀ k < mbqcPlanEdgeRounds plans, ∃ msg, tr[k]? = some (msg,List.ofFn (raw k))) :
    let R := mbqcOriginalRosterGraphReadPath plans S keys mask V x tr step raw
    let v := mbqcOriginalRosterGraphReadRecords plans S keys mask V x tr step raw
    let pad := MBQCOriginalCopyChoices.padTape (fun k => (v k).2) 0 (mbqcPlanEdgeRounds plans)
    (∀ k < mbqcPlanEdgeRounds plans, R.msg k = retainedNext plans keys mask V x (tr.take k)) ∧
    (R.passes 0 (mbqcPlanEdgeRounds plans) pad ↔ validateCopies plans 0 keys mask V x tr = true) := by
  intro R v pad
  refine ⟨fun k hk => ?_,?_⟩
  · obtain ⟨msg,hAt⟩ := hRecord k hk
    exact (mbqcOriginalRosterCuts_replay_read (S := S) plans keys mask V x tr hk (hk.le.trans hTime) step (raw k) msg hAt).1
  · rw [passes_padTape,mbqcOriginalRosterReplay_accept_iff]
    constructor
    · intro h k hk
      obtain ⟨msg,hAt⟩ := hRecord k hk
      have hLocal := mbqcOriginalRosterCuts_replay_read (S := S) plans keys mask V x tr hk (hk.le.trans hTime) step (raw k) msg hAt
      exact hLocal.2.mp (h k (Nat.zero_le _) (by simpa only [Nat.zero_add] using hk))
    · intro h k _ hk
      have hClock : k < mbqcPlanEdgeRounds plans := by simpa only [Nat.zero_add] using hk
      obtain ⟨msg,hAt⟩ := hRecord k hClock
      have hLocal := mbqcOriginalRosterCuts_replay_read (S := S) plans keys mask V x tr hClock (hClock.le.trans hTime) step (raw k) msg hAt
      exact hLocal.2.mpr (h k hClock)

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
