import Theorems.Lem_QSampVerif_NativeMarkedCounterHistoryEffects
import Theorems.Lem_QSampVerif_NativeArenaObservedCounters
import Theorems.Lem_QSampVerif_NativeSourceScheduledCounterReadPath

set_option autoImplicit false
set_option maxRecDepth 11500
set_option maxHeartbeats 3000000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout MarkedReplyPorts MarkedRuntimeAttempt
open Turing BoundedStackExecution E261Clock
open scoped BigOperators Classical Matrix

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private theorem scheduledHistory_traceKey {rounds cap time w t : ℕ} {f : Str → Str}
    (P : Prover) (base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (hWidth : P.size ≤ 2*cap) (ht : t ≤ rounds) :
    let extra := base+(2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let chart := nativeArenaPrefixChart P.n rounds extra t ht
    let read := scheduledHistoryRead (rounds := rounds) (time := time) P base M hWidth
    ∀ (fair : Fin w ↪ Fin extra) (s : Qubits w) (p : NativeArenaHistory (ScheduledHistoryReport P) t)
      (x y : Qubits (arenaWidth P.n rounds extra)),
    x ∘ (fair.trans (arenaTail P.n rounds extra)) = s → nativeArenaHistoryRead read x t = p →
    (∀ j, j ∉ Set.range chart.live → y j = x j) →
    (y ∘ (fair.trans (arenaTail P.n rounds extra)),nativeArenaHistoryRead read y t) = (s,p) := by
  intro extra chart read fair s p x y hFair hPath hy
  have hRead := scheduledHistoryRead_agree (rounds := rounds) (time := time) P base M hWidth chart.live _ chart.support y x hy
  exact Prod.ext ((funext (fun j => hy _ (nativeArenaChartSupport_tail chart.support (fair j)))).trans hFair)
    ((nativeArenaHistoryRead_agree read y x t (fun j _ => congrFun hRead j)).trans hPath)

/-- Counter effects on the literal native prefix
use a common set of recorded histories. The visible seed and raw records
distinguish every branch even in the presence of a quantum reference. -/
theorem scheduledCounter_effectAverage {S : QFHEScheme} {original rounds cap time w : ℕ} {f : Str → Str} (P : Prover)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap)
    (diagnosis continuation policy : ℕ) (right : Bool) (decode : RSPFirstDecoder) (bits C₀ d κ L clip : ℕ)
    (modes : List RSPComputationMode) :
    let K := modes.length
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let extra := base+reserved
    let area := arenaWidth P.n rounds extra
    let place := initialPlace P.n original rounds K bits diagnosis continuation policy reserved
    let read := scheduledHistoryRead (rounds := rounds) (time := time) P base M hWidth
    ∀ (format : Fin rounds → Layered area) (anchor : Fin rounds → Fin 9) (prepass : Layered area),
    let A := fun i => scheduledMarkedAttempt (time := time) P base M hWidth i (format i) (anchor i)
    let seed := ((originalCoins original rounds K bits).trans (initialInBase original rounds K bits diagnosis continuation policy)).trans
      (coreWire base reserved)
    let tape := fun x : Qubits area => (tapeLayout original rounds K bits).read (x ∘ place)
    let X := nativeMarkedRunTrajectory (S := S) A prepass decode C₀ d κ L bits clip modes seed tape
    ∀ (t : ℕ) (ht : t ≤ rounds),
    let chart := nativeArenaPrefixChart P.n rounds extra t ht
    ∀ (ready : Qubits w → Qubits (width original rounds K bits)) (fair : Fin w ↪ Fin extra)
      (log : Qubits w → NativeArenaHistory (ScheduledHistoryReport P) t → Qubits area) (φ : Qubits w → NativeArenaHistory (ScheduledHistoryReport P) t → QState (nativeSourceWidth P.n t)) (a : ℂ),
    (∀ s p, log s p ∘ place = ready s) →
    (∀ s p, log s p ∘ (fair.trans (arenaTail P.n rounds extra)) = s) →
    (∀ s p, nativeArenaHistoryRead read (log s p) t = p) →
    (∀ s p (i : Fin rounds), i.val < t → log s p (attemptPlacement P.n rounds extra i (outcome P.n .expectedBad)) =
      markedPolicyRecord right (readPolicy (original := original) S bits C₀ d κ L modes i (ready s)) 2) →
    (X.state t = ∑ s : Qubits w, ∑ p : NativeArenaHistory (ScheduledHistoryReport P) t, Steane.spectatorAmplitude chart.live (log s p) (a • φ s p)) →
    (∀ (c : SourceCounters t K d) (E : Matrix (Qubits P.n) (Qubits P.n) ℂ),
      (X.counterEffect t c (arenaCore P.n rounds extra) E).re = ‖a‖^2 * ∑ s : Qubits w, ∑ p : NativeArenaHistory (ScheduledHistoryReport P) t,
        if scheduledHistoryCounters S right decode C₀ d κ L bits clip modes (ready s) p = c then
          sourceEffectValue (embedOp E (nativeSourceLiveCore P.n t)) (φ s p) else 0) ∧
    (∀ (c : SourceCounters t K d) (select : Qubits (width original rounds K bits) → Prop),
      (∑ y : Qubits area, if X.counts t y = c ∧ select (y ∘ place) then ‖X.state t y‖^2 else 0) =
        ‖a‖^2 * ∑ s : Qubits w, ∑ p : NativeArenaHistory (ScheduledHistoryReport P) t,
          if scheduledHistoryCounters S right decode C₀ d κ L bits clip modes (ready s) p = c ∧ select (ready s) then
            bornWeight (φ s p) else 0) := by
  intro K base reserved extra area place read format anchor prepass A seed tape X t ht chart ready fair log φ a
    hSeed hFair hPath hExpected hState
  let Path := NativeArenaHistory (ScheduledHistoryReport P) t
  let Key := Qubits w × Path
  let record (p : Key) := log p.1 p.2
  let ket (p : Key) := φ p.1 p.2
  let key (y : Qubits area) : Key := (y ∘ (fair.trans (arenaTail P.n rounds extra)),nativeArenaHistoryRead read y t)
  have hTrace (p : Key) (y : Qubits area) (hy : ∀ j, j ∉ Set.range chart.live → y j = record p j) : key y = p := by
    exact scheduledHistory_traceKey (time := time) P base M hWidth ht fair p.1 p.2 (record p) y (hFair p.1 p.2) (hPath p.1 p.2) hy
  have hPlace (p : Key) (y : Qubits area) (hy : ∀ j, j ∉ Set.range chart.live → y j = record p j) :
      y ∘ place = record p ∘ place := by
    funext j
    exact hy _ (nativeArenaChartSupport_tail chart.support _)
  have hPair : X.state t = ∑ p : Key, Steane.spectatorAmplitude chart.live (record p) (a • ket p) := by
    rw [Fintype.sum_prod_type]
    exact hState
  have hSeedAt (s : Qubits w) (p : Path) : log s p ∘ arenaTail P.n rounds extra ∘ seed =
      ready s ∘ originalCoins original rounds K bits :=
    congrArg (fun x => x ∘ originalCoins original rounds K bits) (hSeed s p)
  have hTapeAt (s : Qubits w) (p : Path) : tape (log s p) = (tapeLayout original rounds K bits).read (ready s) :=
    congrArg ((tapeLayout original rounds K bits).read) (hSeed s p)
  let count (p : Key) := scheduledHistoryCounters S right decode C₀ d κ L bits clip modes (ready p.1) p.2
  have hCount (p : Key) (y : Qubits area) (hy : ∀ j, j ∉ Set.range chart.live → y j = record p j) : X.counts t y = count p := by
    have hAgree := (nativeMarkedRunHistory_agree (S := S) A decode C₀ d κ L bits clip modes seed tape t chart.live _ chart.support y
      (record p) hy (congrArg ((tapeLayout original rounds K bits).read) (hPlace p y hy))).1
    have hRecorded := scheduledHistoryCounters_read (time := time) P base M hWidth S right decode C₀ d κ L bits clip modes
      (ready p.1) t ht p.2 format anchor seed (fun x => tape x) (record p)
      (hPath p.1 p.2) (hSeedAt p.1 p.2) (hTapeAt p.1 p.2) (hExpected p.1 p.2)
    exact hAgree.trans hRecorded
  constructor
  · intro c E
    have hEffect := X.counterEffect_eq_recordedHistory t c chart.live (nativeSourceLiveCore P.n t) (arenaCore P.n rounds extra)
      chart.core record ket a key id Function.injective_id hTrace count hCount hPair E
    rw [Fintype.sum_prod_type] at hEffect
    exact hEffect
  · intro c select
    let event (y : Qubits area) := X.counts t y = c ∧ select (y ∘ place)
    have hEvent (p : Key) (y : Qubits area) (hy : ∀ j, j ∉ Set.range chart.live → y j = record p j) :
        event y ↔ event (record p) := by
      simp only [event,hCount p y hy,hCount p (record p) (fun _ _ => rfl),hPlace p y hy]
    rw [hPair]
    have h := arenaFairHistory_event chart.live record ket a key id Function.injective_id hTrace event hEvent
    dsimp only at h
    refine h.trans ?_
    rw [Fintype.sum_prod_type]
    apply congrArg (‖a‖^2 * ·)
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro p _
    have hc := hCount (s,p) (record (s,p)) (fun _ _ => rfl)
    have hs := hSeed s p
    exact if_congr (by simp only [event,hc,hs,count,record]) rfl rfl

/-- The physical next-tag mass uses the same classical prefix event
through the current raw replies and copied sign. -/
theorem scheduledCounter_tagAverage {S : QFHEScheme} {original rounds cap time w : ℕ} {f : Str → Str} (P : Prover)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap)
    (diagnosis continuation policy : ℕ) (right : Bool) (decode : RSPFirstDecoder) (bits C₀ d κ L clip : ℕ)
    (modes : List RSPComputationMode) :
    let K := modes.length
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let extra := base+reserved
    let area := arenaWidth P.n rounds extra
    let place := initialPlace P.n original rounds K bits diagnosis continuation policy reserved
    let read := scheduledHistoryRead (rounds := rounds) (time := time) P base M hWidth
    ∀ (format : Fin rounds → Layered area) (anchor : Fin rounds → Fin 9) (prepass : Layered area),
    let A := fun i => scheduledMarkedAttempt (time := time) P base M hWidth i (format i) (anchor i)
    let seed := ((originalCoins original rounds K bits).trans (initialInBase original rounds K bits diagnosis continuation policy)).trans
      (coreWire base reserved)
    let tape := fun x : Qubits area => (tapeLayout original rounds K bits).read (x ∘ place)
    let X := nativeMarkedRunTrajectory (S := S) A prepass decode C₀ d κ L bits clip modes seed tape
    ∀ (i : Fin rounds),
    let chart := nativeArenaPrefixChart P.n rounds extra (i.val+1) i.isLt
    ∀ (ready : Qubits w → Qubits (width original rounds K bits)) (fair : Fin w ↪ Fin extra)
      (log : Qubits w → NativeArenaHistory (ScheduledHistoryReport P) (i.val+1) → Qubits area) (φ : Qubits w → NativeArenaHistory (ScheduledHistoryReport P) (i.val+1) → QState (nativeSourceWidth P.n (i.val+1))) (a : ℂ),
    (∀ s p, log s p ∘ place = ready s) →
    (∀ s p, log s p ∘ (fair.trans (arenaTail P.n rounds extra)) = s) →
    (∀ s p, nativeArenaHistoryRead read (log s p) (i.val+1) = p) →
    (∀ s p (j : Fin rounds), j.val < i.val+1 → log s p (attemptPlacement P.n rounds extra j (outcome P.n .expectedBad)) =
      markedPolicyRecord right (readPolicy (original := original) S bits C₀ d κ L modes j (ready s)) 2) →
    (X.state (i.val+1) = ∑ s : Qubits w, ∑ p : NativeArenaHistory (ScheduledHistoryReport P) (i.val+1), Steane.spectatorAmplitude chart.live (log s p) (a • φ s p)) →
    ∀ (c : SourceCounters i.val K d) (tag : SourceAttempt),
      X.tagMass i.val c tag = ‖a‖^2 * ∑ s : Qubits w, ∑ p : NativeArenaHistory (ScheduledHistoryReport P) (i.val+1),
        if scheduledHistoryCounters S right decode C₀ d κ L bits clip modes (ready s) p.1 = c ∧
          scheduledHistoryTag S right decode C₀ d κ L bits clip modes (ready s) p = tag then bornWeight (φ s p) else 0 := by
  intro K base reserved extra area place read format anchor prepass A seed tape X i chart ready fair log φ a
    hSeed hFair hPath hExpected hState
  let t := i.val+1
  let Path := NativeArenaHistory (ScheduledHistoryReport P) (i.val+1)
  let Key := Qubits w × Path
  let record (p : Key) := log p.1 p.2
  let ket (p : Key) := φ p.1 p.2
  let key (y : Qubits area) : Key := (y ∘ (fair.trans (arenaTail P.n rounds extra)),nativeArenaHistoryRead read y t)
  have hTrace (p : Key) (y : Qubits area) (hy : ∀ j, j ∉ Set.range chart.live → y j = record p j) : key y = p := by
    exact scheduledHistory_traceKey (time := time) P base M hWidth i.isLt fair p.1 p.2 (record p) y (hFair p.1 p.2) (hPath p.1 p.2) hy
  have hPlace (p : Key) (y : Qubits area) (hy : ∀ j, j ∉ Set.range chart.live → y j = record p j) :
      y ∘ place = record p ∘ place := by
    funext j
    exact hy _ (nativeArenaChartSupport_tail chart.support _)
  have hPair : X.state t = ∑ p : Qubits w × NativeArenaHistory (ScheduledHistoryReport P) (i.val+1),
      Steane.spectatorAmplitude chart.live (record p) (a • ket p) := by
    rw [Fintype.sum_prod_type]
    exact hState
  have hSeedAt (s : Qubits w) (p : Path) : log s p ∘ arenaTail P.n rounds extra ∘ seed =
      ready s ∘ originalCoins original rounds K bits :=
    congrArg (fun x => x ∘ originalCoins original rounds K bits) (hSeed s p)
  have hTapeAt (s : Qubits w) (p : Path) : tape (log s p) = (tapeLayout original rounds K bits).read (ready s) :=
    congrArg ((tapeLayout original rounds K bits).read) (hSeed s p)
  intro c tag
  let count (p : Key) := scheduledHistoryCounters S right decode C₀ d κ L bits clip modes (ready p.1) p.2.1
  let step (p : Key) := scheduledHistoryTag S right decode C₀ d κ L bits clip modes (ready p.1) p.2
  have hCounts (p : Key) (y : Qubits area) (hy : ∀ j, j ∉ Set.range chart.live → y j = record p j) :
      X.prior i.val y = count p ∧ X.attempt i.val y = step p := by
    have hAgree := nativeMarkedRunHistory_agree (S := S) A decode C₀ d κ L bits clip modes seed tape i.val chart.live _ chart.support y
      (record p) hy (congrArg ((tapeLayout original rounds K bits).read) (hPlace p y hy))
    have hBefore : nativeArenaHistoryRead read (record p) i.val = p.2.1 := congrArg Prod.fst (hPath p.1 p.2)
    have hRecorded := scheduledHistoryCounters_read (time := time) P base M hWidth S right decode C₀ d κ L bits clip modes
      (ready p.1) i.val i.isLt.le p.2.1 format anchor seed (fun x => tape x) (record p)
      hBefore (hSeedAt p.1 p.2) (hTapeAt p.1 p.2) (fun j hj => hExpected p.1 p.2 j (Nat.lt_succ_of_lt hj))
    have hTag := scheduledHistoryTag_read (time := time) P base M hWidth S right decode C₀ d κ L bits clip modes
      (ready p.1) i p.2 format anchor seed (fun x => tape x) (record p)
      (hPath p.1 p.2) (hSeedAt p.1 p.2) (hTapeAt p.1 p.2) (hExpected p.1 p.2)
    exact ⟨hAgree.1.trans hRecorded,hAgree.2.trans hTag⟩
  have hTag := X.tagMass_eq_recordedHistory (I := Qubits w × NativeArenaHistory (ScheduledHistoryReport P) (i.val+1))
    i.val c tag chart.live record ket a key id Function.injective_id hTrace count step hCounts hPair
  rw [Fintype.sum_prod_type] at hTag
  exact hTag

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
