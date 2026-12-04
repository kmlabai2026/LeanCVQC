import Theorems.Lem_QSampVerif_RSPNativeMarkedCounterRun
import Theorems.Lem_QSampVerif_RSPNativeMarkedCausality
import Theorems.Lem_QSampVerif_RSPNativeMarkedScheduledSlot

set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 1050000

namespace QSampVerif.HNTest.NativeLabel.MarkedRuntimeAttempt

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout

/-- A completed physical attempt contributes its actual two raw
reports, saved G/B bit, and required side to the prefix counter. -/
abbrev CounterRecord {n N extra : ℕ} (A : MarkedRuntimeAttempt n N extra) :=
  Qubits A.first.outW.length × Qubits A.second.outW.length × Bool × Bool

def counterRecord {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra) (i : Fin N)
    (x : Qubits (arenaWidth n N extra)) : CounterRecord (A i) :=
  (fun j => x (arenaTail n N extra ((A i).firstPorts.report j)),
    fun j => x (arenaTail n N extra ((A i).secondPorts.report j)),
    x (attemptPlacement n N extra i (kept n).history),
    x (attemptPlacement n N extra i (outcome n .expectedBad)))

abbrev CounterHistory {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra) {t : ℕ} (ht : t ≤ N) :=
  (i : Fin t) → CounterRecord (A ⟨i.val,i.isLt.trans_le ht⟩)

def counterHistory {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra) {t : ℕ} (ht : t ≤ N)
    (x : Qubits (arenaWidth n N extra)) : CounterHistory A ht :=
  fun i => counterRecord A ⟨i.val,i.isLt.trans_le ht⟩ x

noncomputable def decodeCounterHistory {S : QFHEScheme} {n N extra t : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra)
    (ht : t ≤ N) (decode : RSPFirstDecoder) (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode)
    (original : Str) (tape : RSPMarkedTape modes.length) (history : CounterHistory A ht) :
    SourceCounters t modes.length d :=
  let packet (i : ℕ) : Str × Str := if h : i < t then
    ((List.ofFn (history ⟨i,h⟩).1).take clip,(List.ofFn (history ⟨i,h⟩).2.1).take clip) else ([],[])
  let bad (i : ℕ) : Bool := if h : i < t then !(history ⟨i,h⟩).2.2.1 else false
  let expected (i : ℕ) : Bool := if h : i < t then (history ⟨i,h⟩).2.2.2 else false
  rspIndexedMarkedCounters decode C₀ d modes (fun i => rspAttemptCoinsAt S κ L bits i original) packet tape bad expected t

/-- The actual counter at a clock is a function of the protected seed
and the complete earlier physical records. No current input is read. -/
theorem nativeMarkedRunCounters_eq_counterHistory {S : QFHEScheme} {n N extra seedWidth t : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (ht : t ≤ N) (decode : RSPFirstDecoder)
    (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
    (tape : Qubits (arenaWidth n N extra) → RSPMarkedTape modes.length) (x : Qubits (arenaWidth n N extra)) :
    nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape t x =
      decodeCounterHistory (S := S) A ht decode C₀ d κ L bits clip modes
        (List.ofFn (x ∘ arenaTail n N extra ∘ seed)) (tape x) (counterHistory A ht x) := by
  unfold nativeMarkedRunCounters decodeCounterHistory
  apply rspIndexedMarkedCounters_prefix_congr
  · intro j hj
    rfl
  · intro j hj
    have hN : j < N := hj.trans_le ht
    simp only [rawReply,dif_pos hj,dif_pos hN,counterHistory,counterRecord]
  · intro j hj
    have hN : j < N := hj.trans_le ht
    simp only [goodHistoryRead,dif_pos hj,dif_pos hN,counterHistory,counterRecord]
  · intro j hj
    have hN : j < N := hj.trans_le ht
    simp only [outcomeRead,dif_pos hj,dif_pos hN,counterHistory,counterRecord]

end QSampVerif.HNTest.NativeLabel.MarkedRuntimeAttempt

namespace QSampVerif.HNTest.NativeLabel.MarkedReplyPorts

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout MarkedRuntimeAttempt NativeTapeTemplate
open Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The exact original raw replies and copied signed outcomes of earlier
attempts jointly survive the current compiled circuit. -/
theorem scheduled_priorHistoryFiber {rounds cap time privateWidth t : ℕ} {f : Str → Str}
    (P : Prover) (base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap)
    (i : Fin rounds) (ht : t ≤ i.val) (work : Fin rounds → Fin privateWidth ↪ Fin base) :
    let W := Padded.width M.toTM2ComputableAux cap time
    let reserved := (2*rounds)*(W+P.size+4)
    let extra := base+reserved
    let area := arenaWidth P.n rounds extra
    let baseWire := markedFormatterBaseWire P.n rounds base reserved
    ∀ (formats : ∀ j : Fin rounds, PlacedMarkedFormat j ((work j).trans baseWire))
      (anchors : Fin rounds → Fin 9),
    let A := fun j => scheduledMarkedAttempt (time := time) P base M hWidth j (formats j).circuit (anchors j)
    let hN : t ≤ rounds := ht.trans i.isLt.le
    ∀ (record : CounterHistory A hN) (ψ : QState area),
    markedHistoryFiber (counterHistory A hN) record (runLayered ((A i).circuit i) ψ) =
      runLayered ((A i).circuit i) (markedHistoryFiber (counterHistory A hN) record ψ) := by
  intro W reserved extra area baseWire formats anchors A hN record ψ
  apply runLayered_historyFiber_family ((A i).circuit i) (fun j : Fin t => counterRecord A ⟨j.val,j.isLt.trans_le hN⟩)
    record _ ψ
  intro j ξ
  let old : Fin rounds := ⟨j.val,j.isLt.trans_le hN⟩
  have hOld : old < i := j.isLt.trans_le ht
  let fmt := (formats i).inBank (show Set.range ((work i).trans baseWire) ⊆ Set.range baseWire from by
    rintro u ⟨k,rfl⟩
    exact ⟨work i k,rfl⟩)
  let first (x : Qubits area) : Qubits (A old).first.outW.length :=
    x ∘ ((A old).firstPorts.report.trans (arenaTail P.n rounds extra))
  let second (x : Qubits area) : Qubits (A old).second.outW.length :=
    x ∘ ((A old).secondPorts.report.trans (arenaTail P.n rounds extra))
  let auxWire (b : Bool) : Fin (width P.n) := if b then (kept P.n).history else outcome P.n .expectedBad
  let aux (x : Qubits area) := (x (attemptPlacement P.n rounds extra old (auxWire true)),
    x (attemptPlacement P.n rounds extra old (auxWire false)))
  have hAuxOff (b : Bool) : auxWire b ∉ Set.range (proverCore P.n) := by
    rintro ⟨k,hk⟩
    cases b
    · exact (kept P.n).outcomeOff .expectedBad (by decide) ⟨regularTagInputWire P.n k,hk⟩
    · exact (kept P.n).historyOffData ⟨regularTagInputWire P.n k,hk⟩
  have hFirst (ξ : QState area) :
      markedHistoryFiber first (record j).1 (runLayered ((A i).circuit i) ξ) =
      runLayered ((A i).circuit i) (markedHistoryFiber first (record j).1 ξ) :=
    scheduledMarkedAttempt_placedFormat_rawFiber (time := time) P base M hWidth i old false hOld fmt
      (anchors i) (record j).1 ξ
  have hSecond (ξ : QState area) :
      markedHistoryFiber second (record j).2.1 (runLayered ((A i).circuit i) ξ) =
      runLayered ((A i).circuit i) (markedHistoryFiber second (record j).2.1 ξ) :=
    scheduledMarkedAttempt_placedFormat_rawFiber (time := time) P base M hWidth i old true hOld fmt
      (anchors i) (record j).2.1 ξ
  have hAux (ξ : QState area) :
      markedHistoryFiber aux (record j).2.2 (runLayered ((A i).circuit i) ξ) =
      runLayered ((A i).circuit i) (markedHistoryFiber aux (record j).2.2 ξ) :=
    scheduledMarkedAttempt_olderAuxFiber (time := time) P base M hWidth i old hOld.ne (work i) auxWire hAuxOff
      (fun q => (q true,q false)) (record j).2.2 (formats i) (anchors i) ξ
  have hTail (ξ : QState area) := runLayered_historyFiber_pair ((A i).circuit i) second aux
    (record j).2.1 (record j).2.2 hSecond hAux ξ
  have hAll := runLayered_historyFiber_pair ((A i).circuit i) first (fun x => (second x,aux x))
    (record j).1 ((record j).2.1,(record j).2.2) hFirst hTail ξ
  exact hAll

/-- The current circuit preserves every joint event defined from its
earlier counters and the protected original/auxiliary tape. In
particular, the current private keep bit can be retained in that event. -/
theorem scheduled_priorCounterFiber {S : QFHEScheme} {rounds cap time privateWidth tapeWidth original t : ℕ}
    {f : Str → Str} {H : Type*} [DecidableEq H] (P : Prover) (base : ℕ)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap)
    (i : Fin rounds) (ht : t ≤ i.val) (work : Fin rounds → Fin privateWidth ↪ Fin base)
    (tapeInBase : Fin tapeWidth ↪ Fin base) (hOff : ∀ j, tapeInBase j ∉ Set.range (work i))
    (seedInTape : Fin original ↪ Fin tapeWidth) (decode : RSPFirstDecoder) (C₀ d κ L bits clip : ℕ)
    (modes : List RSPComputationMode) (tape : Qubits tapeWidth → RSPMarkedTape modes.length)
    (event : SourceCounters t modes.length d → Qubits tapeWidth → H) (h : H) :
    let W := Padded.width M.toTM2ComputableAux cap time
    let reserved := (2*rounds)*(W+P.size+4)
    let extra := base+reserved
    let area := arenaWidth P.n rounds extra
    let baseWire := markedFormatterBaseWire P.n rounds base reserved
    ∀ (formats : ∀ j : Fin rounds, PlacedMarkedFormat j ((work j).trans baseWire))
      (anchors : Fin rounds → Fin 9) (ψ : QState area),
    let A := fun j => scheduledMarkedAttempt (time := time) P base M hWidth j (formats j).circuit (anchors j)
    let seed := (seedInTape.trans tapeInBase).trans (NativePacket.coreWire base reserved)
    let readTape (x : Qubits area) := x ∘ baseWire ∘ tapeInBase
    let read (x : Qubits area) :=
      event (nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed (tape ∘ readTape) t x) (readTape x)
    markedHistoryFiber read h (runLayered ((A i).circuit i) ψ) =
      runLayered ((A i).circuit i) (markedHistoryFiber read h ψ) := by
  intro W reserved extra area baseWire formats anchors ψ A seed readTape read
  let hN : t ≤ rounds := ht.trans i.isLt.le
  classical
  letI : DecidableEq (Qubits tapeWidth × CounterHistory A hN) := instDecidableEqProd
  let whole (x : Qubits area) := (readTape x,counterHistory A hN x)
  let recode (r : Qubits tapeWidth × CounterHistory A hN) :=
    event (decodeCounterHistory (S := S) A hN decode C₀ d κ L bits clip modes
      (List.ofFn (r.1 ∘ seedInTape)) (tape r.1) r.2) r.1
  have hDecode : recode ∘ whole = read := by
    funext x
    have h := nativeMarkedRunCounters_eq_counterHistory (S := S) A hN decode C₀ d κ L bits clip modes seed
      (tape ∘ readTape) x
    exact congrArg (fun counts => event counts (readTape x)) h.symm
  have hTape (a : Qubits tapeWidth) (φ : QState area) :
      markedHistoryFiber readTape a (runLayered ((A i).circuit i) φ) =
        runLayered ((A i).circuit i) (markedHistoryFiber readTape a φ) :=
    scheduledMarkedAttempt_baseFiber (time := time) P base M hWidth i (work i) tapeInBase hOff id a
      (formats i) (anchors i) φ
  have hHistory (a : CounterHistory A hN) (φ : QState area) :
      markedHistoryFiber (counterHistory A hN) a (runLayered ((A i).circuit i) φ) =
        runLayered ((A i).circuit i) (markedHistoryFiber (counterHistory A hN) a φ) :=
    scheduled_priorHistoryFiber (time := time) P base M hWidth i ht work formats anchors a φ
  have hWhole (r : Qubits tapeWidth × CounterHistory A hN) (φ : QState area) :
      markedHistoryFiber whole r (runLayered ((A i).circuit i) φ) =
        runLayered ((A i).circuit i) (markedHistoryFiber whole r φ) := by
    obtain ⟨a,b⟩ := r
    exact runLayered_historyFiber_pair ((A i).circuit i) readTape (counterHistory A hN) a b (hTape a) (hHistory b) φ
  have hResult := runLayered_historyFiber_decode ((A i).circuit i) whole recode h hWhole ψ
  rw [hDecode] at hResult
  exact hResult

end QSampVerif.HNTest.NativeLabel.MarkedReplyPorts
