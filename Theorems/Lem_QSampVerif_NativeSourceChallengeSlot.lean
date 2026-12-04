import Theorems.Lem_QSampVerif_NativeSourceSelectedPlacement
import Theorems.Lem_QSampVerif_NativeSourceRetainedGroupedCut

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket

namespace NativeSourceLoggedCall

/-- Reindex the same native local call over an equal allocated tape width. -/
def withTapeWidth {n m tape tape' : ℕ} (T : NativeSourceLoggedCall n m tape) (h : tape = tape') :
    NativeSourceLoggedCall n m tape' := h ▸ T

theorem withTapeWidth_static {n m tape tape' : ℕ} (T : NativeSourceLoggedCall n m tape) (h : tape = tape') :
    let moved := T.withTapeWidth h
    let addr := (finCongr h).toEmbedding
    moved.call.seed ∘ addr = T.call.seed ∧ moved.call.input = T.call.input ∧
      moved.ports = addr ∘ T.ports ∧ moved.tests = T.tests.map (fun t => (addr t.1,t.2)) := by
  subst tape'
  refine ⟨rfl,rfl,rfl,?_⟩
  have hId (t : Fin tape × Bool) : ((finCongr (rfl : tape = tape)).toEmbedding t.1,t.2) = t := by
    cases t
    rfl
  simp only [withTapeWidth,hId]
  change T.tests = T.tests.map id
  rw [List.map_id]

theorem withTapeWidth_placed {n m final tape tape' total : ℕ} (T : NativeSourceLoggedCall n m tape)
    (h : tape = tape') (chart : Fin m ↪ Fin final) (slot : Fin tape' ↪ Fin total) :
    (T.withTapeWidth h).call.placed chart slot =
      T.call.placed chart ((finCongr h).toEmbedding.trans slot) := by
  subst tape'
  rfl

end NativeSourceLoggedCall

/-- Both the selected ciphertext and the signed word leave the
initial tape, quantum input placement and protected guards identical. -/
theorem nativeSourceRetainedWordLoggedCall_static_word {n : ℕ} (first next : RoundStep n)
    (left right : Str) (anchor : Fin 9) (a b : Layered (regularTagWidth n)) (work : ℕ) :
    let P := nativeSourceRetainedWordLoggedCall first next left anchor a work
    let Q := nativeSourceRetainedWordLoggedCall first next right anchor b work
    P.call.seed = Q.call.seed ∧ P.call.input = Q.call.input ∧ P.ports = Q.ports ∧ P.tests = Q.tests := by
  intro P Q
  let r := first.outW.length
  let s := (reentryResponseStep next anchor []).outW.length
  have hSeed (msg : Str) (word : Layered (regularTagWidth n)) :
      (nativeSourceRetainedWordLoggedCall first next msg anchor word work).call.seed =
        nativeSourceAttemptSeed r s work := rfl
  have hInput (msg : Str) (word : Layered (regularTagWidth n)) :
      (nativeSourceRetainedWordLoggedCall first next msg anchor word work).call.input = regularTagInputWire n := rfl
  have hPorts (msg : Str) (word : Layered (regularTagWidth n)) :
      (nativeSourceRetainedWordLoggedCall first next msg anchor word work).ports = nativeSourceAttemptAnswer r s work := rfl
  have hTests (msg : Str) (word : Layered (regularTagWidth n)) :
      (nativeSourceRetainedWordLoggedCall first next msg anchor word work).tests = [] := rfl
  exact ⟨(hSeed left a).trans (hSeed right b).symm,(hInput left a).trans (hInput right b).symm,
    (hPorts left a).trans (hPorts right b).symm,(hTests left a).trans (hTests right b).symm⟩

/-- Realize a fixed signed word at the original selected source slot,
with the actual live chart and its assigned tape size. -/
noncomputable def nativeSourceSelectedClockCall {n m tape : ℕ} (first next : RoundStep n)
    (message : Str) (anchor : Fin 9) (word : Layered (regularTagWidth n)) (work : ℕ)
    (hLive : regularTagWidth n = m)
    (hTape : nativeSourceAttemptTapeWidth first.outW.length (reentryResponseStep next anchor []).outW.length work = tape) :
    NativeSourceLoggedCall n m tape :=
  ((nativeSourceRetainedWordLoggedCall first next message anchor word work).withOutputWidth hLive).withTapeWidth hTape

theorem nativeSourceSelectedClockCall_static {n m tape : ℕ} (first next : RoundStep n)
    (left right : Str) (anchor : Fin 9) (a b : Layered (regularTagWidth n)) (work : ℕ)
    (hLive : regularTagWidth n = m)
    (hTape : nativeSourceAttemptTapeWidth first.outW.length (reentryResponseStep next anchor []).outW.length work = tape) :
    let P := nativeSourceSelectedClockCall first next left anchor a work hLive hTape
    let Q := nativeSourceSelectedClockCall first next right anchor b work hLive hTape
    P.call.seed = Q.call.seed ∧ P.call.input = Q.call.input ∧ P.ports = Q.ports ∧ P.tests = Q.tests := by
  subst m tape
  exact nativeSourceRetainedWordLoggedCall_static_word first next left right anchor a b work

theorem nativeSourceSelectedClockCall_placed {n m tape final total : ℕ} (first next : RoundStep n)
    (message : Str) (anchor : Fin 9) (word : Layered (regularTagWidth n)) (work : ℕ)
    (hLive : regularTagWidth n = m)
    (hTape : nativeSourceAttemptTapeWidth first.outW.length (reentryResponseStep next anchor []).outW.length work = tape)
    (chart : Fin m ↪ Fin final) (slot : Fin tape ↪ Fin total) :
    let r := first.outW.length
    let s := (reentryResponseStep next anchor []).outW.length
    let F := nativeSourceAttemptFirstRaw r s work
    let L := nativeSourceAttemptAnswer r s work
    let R := nativeSourceAttemptSecondRaw r s work
    let place := (finCongr hTape).toEmbedding.trans slot
    let live := (finCongr hLive).toEmbedding.trans chart
    ((nativeSourceSelectedClockCall first next message anchor word work hLive hTape).call.placed chart slot).circuit =
      Steane.embedCircuit (sourceTapeChartPlacement live total)
        (nativeSourceTapeFixedRetainedWord first next message anchor word (F.trans place) (L.trans place) (R.trans place)) := by
  intro r s F L R place live
  unfold nativeSourceSelectedClockCall
  rw [NativeSourceLoggedCall.withTapeWidth_placed,NativeSourceLoggedCall.withOutputWidth_placed]
  exact nativeSourceRetainedWordLoggedCall_placed first next message anchor word work live place

theorem nativeSourceSelectedClockCall_seed {n m tape : ℕ} (first next : RoundStep n)
    (message : Str) (anchor : Fin 9) (word : Layered (regularTagWidth n)) (work : ℕ)
    (hLive : regularTagWidth n = m)
    (hTape : nativeSourceAttemptTapeWidth first.outW.length (reentryResponseStep next anchor []).outW.length work = tape) :
    (nativeSourceSelectedClockCall first next message anchor word work hLive hTape).call.seed ∘ (finCongr hTape).toEmbedding =
      nativeSourceAttemptSeed first.outW.length (reentryResponseStep next anchor []).outW.length work := by
  subst m tape
  rfl

/-- The chosen stage keeps its raw reply distinct from the written
label and the reserved second reply. Its initial raw cells are zero. -/
theorem nativeSourceChallengeSlot_ready {n N : ℕ} (width : Fin N → ℕ) (cut : Fin N)
    (first next : RoundStep n) (anchor : Fin 9) (work : ℕ)
    (seed : ∀ i, Qubits (width i)) :
    let r := first.outW.length
    let s := (reentryResponseStep next anchor []).outW.length
    ∀ (hWidth : nativeSourceAttemptTapeWidth r s work = width cut),
      let addr := (finCongr hWidth).toEmbedding
      let slot := nativeSourceTapeSlice width cut
      let p := addr.trans slot
      let F := nativeSourceAttemptFirstRaw r s work
      let L := nativeSourceAttemptAnswer r s work
      let R := nativeSourceAttemptSecondRaw r s work
      seed cut ∘ addr = nativeSourceAttemptSeed r s work →
      (∀ j, (F.trans p) j ∈ Set.range slot) ∧
      (∀ j, nativeSourceTapeSeed width seed ((F.trans p) j) = false) ∧
      (∀ j, (F.trans p) j ∉ Set.range (L.trans p)) ∧
      (∀ j, (F.trans p) j ∉ Set.range (R.trans p)) := by
  intro r s hWidth addr slot p F L R hSeed
  refine ⟨fun j => ⟨addr (F j),rfl⟩,?_,?_,?_⟩
  · intro j
    have hTape := nativeSourceTapeSeed_slice width seed cut
    exact (congrFun hTape (addr (F j))).trans
      ((congrFun hSeed (F j)).trans (nativeSourceAttemptSeed_blank r s work 0 (by decide) j))
  · intro j
    rintro ⟨l,hl⟩
    exact nativeSourceTapeSlice_off (nativeSourceAttemptSlices r s work) (by decide : (0 : Fin 6) ≠ 2) j
      ⟨l,(p.injective hl)⟩
  · intro j
    rintro ⟨l,hl⟩
    exact nativeSourceTapeSlice_off (nativeSourceAttemptSlices r s work) (by decide : (0 : Fin 6) ≠ 1) j
      ⟨l,(p.injective hl)⟩

end QSampVerif.HNTest.NativeLabel
