import Theorems.Lem_QSampVerif_NativeSourceScheduledChronology
import Theorems.Lem_QSampVerif_RSPNativeMarkedCausality

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1650000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeMarkedKeepLayout MarkedReplyPorts MarkedRuntimeAttempt
open Turing NativeTapeTemplate BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

def scheduledHistoryReplies {P : Prover} {t : ℕ} (clip : ℕ) (p : NativeArenaHistory (ScheduledHistoryReport P) t)
    (j : ℕ) : Str × Str := if h : j < t then
  let r := nativeArenaHistoryGet t p j h
  ((List.ofFn r.1).take clip,(List.ofFn r.2.2).take clip)
  else ([],[])

def scheduledHistoryBad {P : Prover} {t : ℕ} (p : NativeArenaHistory (ScheduledHistoryReport P) t) (j : ℕ) : Bool :=
  if h : j < t then !(nativeArenaHistoryGet t p j h).2.1.1 else false

noncomputable def scheduledHistoryExpected {original rounds : ℕ} (S : QFHEScheme) (right : Bool) (C₀ d κ L bits : ℕ)
    (modes : List RSPComputationMode) (init : Qubits (width original rounds modes.length bits)) (j : ℕ) : Bool :=
  if h : j < rounds then markedPolicyRecord right (readPolicy (original := original) S bits C₀ d κ L modes ⟨j,h⟩ init) 2 else false

/-- The counters of one exact recorded path are computed from its
logical seed, the original raw replies and the copied G/B outcomes. -/
noncomputable def scheduledHistoryCounters {original rounds t : ℕ} {P : Prover} (S : QFHEScheme) (right : Bool)
    (decode : RSPFirstDecoder) (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode)
    (init : Qubits (width original rounds modes.length bits)) (p : NativeArenaHistory (ScheduledHistoryReport P) t) :
    SourceCounters t modes.length d :=
  let K := modes.length
  rspIndexedMarkedCounters decode C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (init ∘ originalCoins original rounds K bits)))
    (scheduledHistoryReplies clip p) ((tapeLayout original rounds K bits).read init) (scheduledHistoryBad p)
    (scheduledHistoryExpected (original := original) S right C₀ d κ L bits modes init) t

/-- The live physical prefix counter agrees with the exact logical
counter on its recorded branch. Every predicate reads the literal
original clipped raw ports in their chronological order. -/
theorem scheduledHistoryCounters_read {original rounds cap time : ℕ} {f : Str → Str} (P : Prover) (base : ℕ)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap)
    (S : QFHEScheme) (right : Bool) (decode : RSPFirstDecoder) (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode)
    (init : Qubits (width original rounds modes.length bits)) (t : ℕ) (ht : t ≤ rounds)
    (p : NativeArenaHistory (ScheduledHistoryReport P) t) :
    let extra := base+(2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let area := arenaWidth P.n rounds extra
    let read := scheduledHistoryRead (rounds := rounds) (time := time) P base M hWidth
    ∀ (format : Fin rounds → Layered area) (anchor : Fin rounds → Fin 9) (seed : Fin original ↪ Fin extra)
      (tape : Qubits area → RSPMarkedTape modes.length) (log : Qubits area),
    let A := fun i => scheduledMarkedAttempt (time := time) P base M hWidth i (format i) (anchor i)
    nativeArenaHistoryRead read log t = p →
    log ∘ arenaTail P.n rounds extra ∘ seed = init ∘ originalCoins original rounds modes.length bits →
    tape log = (tapeLayout original rounds modes.length bits).read init →
    (∀ i : Fin rounds, i.val < t → log (attemptPlacement P.n rounds extra i (outcome P.n .expectedBad)) =
      markedPolicyRecord right (readPolicy (original := original) S bits C₀ d κ L modes i init) 2) →
    nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape t log =
      scheduledHistoryCounters S right decode C₀ d κ L bits clip modes init p := by
  intro extra area read format anchor seed tape log A hRead hSeed hTape hExpected
  let coins := fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (init ∘ originalCoins original rounds modes.length bits))
  let aux := (tapeLayout original rounds modes.length bits).read init
  let exp := scheduledHistoryExpected (original := original) S right C₀ d κ L bits modes init
  have hRecord (j : ℕ) (hj : j < t) : nativeArenaHistoryGet t p j hj = read j log :=
    (congrArg (fun q => nativeArenaHistoryGet t q j hj) hRead.symm).trans (nativeArenaHistoryGet_read read log t j hj)
  change rspIndexedMarkedCounters decode C₀ d modes
    (fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (log ∘ arenaTail P.n rounds extra ∘ seed)))
    (rawReply A clip log) (tape log) (fun j => !goodHistoryRead log j) (outcomeRead log .expectedBad) t =
      rspIndexedMarkedCounters decode C₀ d modes coins (scheduledHistoryReplies clip p) aux (scheduledHistoryBad p) exp t
  rw [hSeed,hTape]
  apply rspIndexedMarkedCounters_prefix_congr
  · exact fun _ _ => rfl
  · intro j hj
    have hRound := hj.trans_le ht
    rw [scheduledHistoryReplies,dif_pos hj,hRecord j hj]
    simp only [rawReply,scheduledHistoryRead,read,dif_pos hRound,nativeArenaAttemptRead] <;> rfl
  · intro j hj
    have hRound := hj.trans_le ht
    rw [scheduledHistoryBad,dif_pos hj,hRecord j hj]
    simp only [goodHistoryRead,scheduledHistoryRead,read,dif_pos hRound,nativeArenaAttemptRead] <;> rfl
  · intro j hj
    have hRound := hj.trans_le ht
    simpa only [outcomeRead,exp,scheduledHistoryExpected,dif_pos hRound] using hExpected ⟨j,hRound⟩ hj

/-- At a current recorded attempt the tag uses its original raw pair and
sign, together with the counters from the strict earlier prefix. -/
noncomputable def scheduledHistoryTag {original rounds t : ℕ} {P : Prover} (S : QFHEScheme) (right : Bool)
    (decode : RSPFirstDecoder) (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode)
    (init : Qubits (width original rounds modes.length bits)) (p : NativeArenaHistory (ScheduledHistoryReport P) (t+1)) :
    SourceAttempt :=
  let K := modes.length
  let C := scheduledHistoryCounters (original := original) S right decode C₀ d κ L bits clip modes init p.1
  (rspIndexedMarkedCounterReport decode C₀ d modes
    (fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (init ∘ originalCoins original rounds K bits)))
    (scheduledHistoryReplies clip p) ((tapeLayout original rounds K bits).read init) (scheduledHistoryBad p)
    (scheduledHistoryExpected (original := original) S right C₀ d κ L bits modes init) t C.keeps.val).attempt C

theorem scheduledHistoryTag_read {original rounds cap time : ℕ} {f : Str → Str} (P : Prover) (base : ℕ)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap)
    (S : QFHEScheme) (right : Bool) (decode : RSPFirstDecoder) (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode)
    (init : Qubits (width original rounds modes.length bits)) (i : Fin rounds)
    (p : NativeArenaHistory (ScheduledHistoryReport P) (i.val+1)) :
    let extra := base+(2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let area := arenaWidth P.n rounds extra
    let read := scheduledHistoryRead (rounds := rounds) (time := time) P base M hWidth
    ∀ (format : Fin rounds → Layered area) (anchor : Fin rounds → Fin 9) (seed : Fin original ↪ Fin extra)
      (tape : Qubits area → RSPMarkedTape modes.length) (log : Qubits area),
    let A := fun j => scheduledMarkedAttempt (time := time) P base M hWidth j (format j) (anchor j)
    nativeArenaHistoryRead read log (i.val+1) = p →
    log ∘ arenaTail P.n rounds extra ∘ seed = init ∘ originalCoins original rounds modes.length bits →
    tape log = (tapeLayout original rounds modes.length bits).read init →
    (∀ j : Fin rounds, j.val < i.val+1 → log (attemptPlacement P.n rounds extra j (outcome P.n .expectedBad)) =
      markedPolicyRecord right (readPolicy (original := original) S bits C₀ d κ L modes j init) 2) →
    nativeMarkedRunAttempt (S := S) A decode C₀ d κ L bits clip modes seed tape i.val log =
      scheduledHistoryTag (original := original) S right decode C₀ d κ L bits clip modes init p := by
  intro extra area read format anchor seed tape log A hRead hSeed hTape hExpected
  have hPrior : nativeArenaHistoryRead read log i.val = p.1 :=
    congrArg (fun q : NativeArenaHistory (ScheduledHistoryReport P) (i.val+1) => q.1) hRead
  have hCurrent : read i.val log = p.2 :=
    congrArg (fun q : NativeArenaHistory (ScheduledHistoryReport P) (i.val+1) => q.2) hRead
  have hPick : nativeArenaHistoryGet (i.val+1) p i.val (Nat.lt_succ_self _) = read i.val log := by
    simpa only [nativeArenaHistoryGet,dif_pos rfl,dif_pos trivial] using hCurrent.symm
  have hCounts := scheduledHistoryCounters_read (original := original) (time := time) P base M hWidth S right decode C₀ d κ L bits clip modes
    init i.val i.isLt.le p.1 format anchor seed tape log hPrior hSeed hTape (fun j h => hExpected j (Nat.lt_succ_of_lt h))
  have hReply : rawReply A clip log i.val = scheduledHistoryReplies clip p i.val := by
    rw [scheduledHistoryReplies,dif_pos (Nat.lt_succ_self _),hPick]
    simp only [rawReply,read,scheduledHistoryRead,dif_pos i.isLt,nativeArenaAttemptRead] <;> rfl
  have hBad : (!goodHistoryRead log i.val) = scheduledHistoryBad p i.val := by
    rw [scheduledHistoryBad,dif_pos (Nat.lt_succ_self _),hPick]
    simp only [goodHistoryRead,read,scheduledHistoryRead,dif_pos i.isLt,nativeArenaAttemptRead] <;> rfl
  have hSide : outcomeRead log .expectedBad i.val = scheduledHistoryExpected (original := original) S right C₀ d κ L bits modes init i.val := by
    simpa only [outcomeRead,scheduledHistoryExpected,dif_pos i.isLt] using hExpected i (Nat.lt_succ_self _)
  unfold nativeMarkedRunAttempt scheduledHistoryTag
  dsimp only
  rw [hCounts,hSeed,hTape]
  simp only [rspIndexedMarkedCounterReport,rspIndexedWin,hReply,hBad,hSide]

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
