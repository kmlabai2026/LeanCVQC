import Theorems.Lem_QSampVerif_NativeRuntimeReplySlices
import Theorems.Lem_QSampVerif_NativeSpectatorAmplitude
import Theorems.Lem_QSampVerif_NativeMarkedChartReply

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7800

namespace QSampVerif.HNTest.NativeLabel.MarkedReplyPorts

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript NativeMarkedKeepLayout
open scoped BigOperators Classical Matrix

/-- A literal original reply reads its prepared message with the
loading workspace and copied report initialized. -/
def Prepared {n extra : ℕ} {s : RoundStep n} (L : MarkedReplyPorts s extra) (rounds : ℕ) (msg : Str)
    (x : Qubits (arenaWidth n rounds extra)) : Prop :=
  (∀ j, x (arenaTail n rounds extra (L.tape (L.bank.input j))) = (padEnc msg).getD j.val false) ∧
    (∀ j, x (arenaTail n rounds extra (L.tape (L.bank.scratch j))) = false) ∧
    ∀ j, x (arenaTail n rounds extra (L.report j)) = false

/-- The literal reply carries an arbitrary live quantum chart, writes
its own raw packet, and leaves the prepared message workspace unchanged. -/
theorem circuit_spectatorAmplitude {n k extra : ℕ} {s : RoundStep n} (L : MarkedReplyPorts s extra) (rounds : ℕ)
    (live : Fin k ↪ Fin (arenaWidth n rounds extra)) (core : Fin n ↪ Fin k)
    (hCore : core.trans live = arenaCore n rounds extra)
    (hTapeOff : ∀ j, arenaTail n rounds extra (L.tape j) ∉ Set.range live)
    (hReportOff : ∀ j, arenaTail n rounds extra (L.report j) ∉ Set.range live)
    (msg : Str) (x : Qubits (arenaWidth n rounds extra)) (φ : QState k)
    (hInput : ∀ j, x (arenaTail n rounds extra (L.tape (L.bank.input j))) = (padEnc msg).getD j.val false)
    (hScratch : ∀ j, x (arenaTail n rounds extra (L.tape (L.bank.scratch j))) = false)
    (hReport : ∀ j, x (arenaTail n rounds extra (L.report j)) = false)
    (y : Qubits (arenaWidth n rounds extra)) :
    let report := L.report.trans (arenaTail n rounds extra)
    let raw := y ∘ report
    runLayered (L.circuit rounds) (Steane.spectatorAmplitude live x φ) y =
      Steane.spectatorAmplitude live (Steane.replaceBits report x raw) (nativeChartResponse core s msg φ raw) y := by
  intro report raw
  let coreWire := arenaCore n rounds extra
  let ψ := Steane.spectatorAmplitude live x φ
  let reset := Steane.replaceBits report y (fun _ => false)
  let saved := Steane.replaceBits report x raw
  let off := {j : Fin (arenaWidth n rounds extra) // j ∉ Set.range live}
  let same : Prop := ∀ j : off, y j.val = saved j.val
  have hReady (z : Qubits (n+L.tapeWidth+s.outW.length)) :
      let q := Steane.replaceBits (L.placement rounds) y z
      ψ q ≠ 0 →
      (∀ j, q (arenaTail n rounds extra (L.tape (L.bank.input j))) = (padEnc msg).getD j.val false) ∧
      (∀ j, q (arenaTail n rounds extra (L.tape (L.bank.scratch j))) = false) ∧ q ∘ report = (fun _ => false) := by
    intro q hq
    have hSame : ∀ j, j ∉ Set.range live → q j = x j := by
      by_contra h
      exact hq (by rw [show ψ q = _ from Steane.spectatorAmplitude_apply live x φ q,if_neg h])
    exact ⟨fun j => (hSame _ (hTapeOff _)).trans (hInput j),
      fun j => (hSame _ (hTapeOff _)).trans (hScratch j),
      funext fun j => (hSame _ (hReportOff _)).trans (hReport j)⟩
  let body (v : Qubits n) := Steane.replaceBits (L.placement rounds) y
    (runtimeReplyBasis v (y ∘ arenaTail n rounds extra ∘ L.tape) (fun _ : Fin s.outW.length => false))
  let state : QState n := fun v => ψ (body v)
  let outcome : Outcome (some s) := raw
  have hRun : runLayered (L.circuit rounds) ψ y = response (some s) msg state outcome (y ∘ coreWire) :=
    L.circuit_prepared_fiber rounds msg ψ y hReady
  have hBody (v : Qubits n) : body v = Steane.replaceBits coreWire reset v := L.replaceBits_placement_basis rounds y v _
  have hNoCore (j : Fin (arenaWidth n rounds extra)) (hj : j ∉ Set.range live) : j ∉ Set.range coreWire := by
    rintro ⟨u,hu⟩
    exact hj ⟨core u,(congrArg (fun e : Fin n ↪ Fin (arenaWidth n rounds extra) => e u) hCore).trans hu⟩
  have hMatches (v : Qubits n) : (∀ j, j ∉ Set.range live → body v j = x j) ↔ same := by
    constructor
    · intro h j
      by_cases hj : j.val ∈ Set.range report
      · obtain ⟨u,hu⟩ := hj
        change y j.val = Steane.replaceBits report x raw j.val
        rw [← hu,Steane.replaceBits_inside]
        rfl
      · have he := h j.val j.property
        rw [hBody,Steane.replaceBits_outside _ _ _ _ (hNoCore _ j.property)] at he
        exact (Steane.replaceBits_outside report y (fun _ => false) _ hj).symm.trans
          (he.trans (Steane.replaceBits_outside report x raw _ hj).symm)
    · intro h j hj
      rw [hBody,Steane.replaceBits_outside _ _ _ _ (hNoCore j hj)]
      by_cases hr : j ∈ Set.range report
      · obtain ⟨u,rfl⟩ := hr
        exact (Steane.replaceBits_inside report y (fun _ => false) u).trans (hReport u).symm
      · exact (Steane.replaceBits_outside report y (fun _ => false) _ hr).trans
          ((h ⟨j,hj⟩).trans (Steane.replaceBits_outside report x raw _ hr))
  have hRestrict : reset ∘ live = y ∘ live := by
    funext j
    change Steane.replaceBits report y (fun _ => false) (live j) = y (live j)
    apply Steane.replaceBits_outside
    rintro ⟨u,hu⟩
    exact hReportOff u ⟨j,hu.symm⟩
  have hBodyLive (v : Qubits n) : body v ∘ live = Steane.replaceBits core (y ∘ live) v := by
    have hNested := Steane.replaceBits_nested core live reset (reset ∘ live) v
    rw [hCore,Steane.replaceBits_restrict] at hNested
    rw [hBody,← hNested,hRestrict]
    exact funext (Steane.replaceBits_inside live reset _)
  have hState : state = if same then (fun v => φ (Steane.replaceBits core (y ∘ live) v)) else 0 := by
    by_cases hs : same
    · rw [if_pos hs]
      funext v
      change Steane.spectatorAmplitude live x φ (body v) = _
      rw [Steane.spectatorAmplitude_apply, if_pos ((hMatches v).mpr hs), hBodyLive]
    · rw [if_neg hs]
      funext v
      change Steane.spectatorAmplitude live x φ (body v) = 0
      exact (Steane.spectatorAmplitude_apply live x φ _).trans (if_neg (fun h => hs ((hMatches v).mp h)))
  have hY : (∀ j, j ∉ Set.range live → y j = saved j) ↔ same :=
    ⟨fun h j => h j.val j.property,fun h j hj => h ⟨j,hj⟩⟩
  have hCoreRead : (y ∘ live) ∘ core = y ∘ coreWire := by
    funext j
    exact congrArg y (congrArg (fun e : Fin n ↪ Fin (arenaWidth n rounds extra) => e j) hCore)
  let result := nativeChartResponse core s msg φ raw (y ∘ live)
  have hRhs : Steane.spectatorAmplitude live saved (nativeChartResponse core s msg φ raw) y =
      (if same then result else 0) :=
    (Steane.spectatorAmplitude_apply live saved _ y).trans (if_congr hY rfl rfl)
  refine hRun.trans (Eq.trans ?_ hRhs.symm)
  by_cases hs : same
  · let slice : QState n := fun v => φ (Steane.replaceBits core (y ∘ live) v)
    have hSlice : state = slice := hState.trans (if_pos hs)
    exact (congrArg (fun p => response (some s) msg p outcome (y ∘ coreWire)) hSlice).trans
      ((congrArg (response (some s) msg slice outcome) hCoreRead.symm).trans (if_pos hs).symm)
  · have hZero : state = 0 := hState.trans (if_neg hs)
    have hResponse : response (some s) msg (0 : QState n) outcome (y ∘ coreWire) = 0 := by
      change project s.outW raw (runLayered s.circ (loadX s.inW (padEnc msg) (0 : QState n))) (y ∘ coreWire) = 0
      rw [← s.responseMatrix_mulVec,Matrix.mulVec_zero]
      simp [project]
    exact (congrArg (fun p => response (some s) msg p outcome (y ∘ coreWire)) hZero).trans
      (hResponse.trans (if_neg hs).symm)

/-- Each raw result stays in its own immutable bank. The coherent sum
over those results carries exactly the projected original response. -/
theorem circuit_spectatorAmplitude_sum {n k extra : ℕ} {s : RoundStep n} (L : MarkedReplyPorts s extra) (rounds : ℕ)
    (live : Fin k ↪ Fin (arenaWidth n rounds extra)) (core : Fin n ↪ Fin k)
    (hCore : core.trans live = arenaCore n rounds extra)
    (hTapeOff : ∀ j, arenaTail n rounds extra (L.tape j) ∉ Set.range live)
    (hReportOff : ∀ j, arenaTail n rounds extra (L.report j) ∉ Set.range live)
    (msg : Str) (x : Qubits (arenaWidth n rounds extra)) (φ : QState k)
    (hInput : ∀ j, x (arenaTail n rounds extra (L.tape (L.bank.input j))) = (padEnc msg).getD j.val false)
    (hScratch : ∀ j, x (arenaTail n rounds extra (L.tape (L.bank.scratch j))) = false)
    (hReport : ∀ j, x (arenaTail n rounds extra (L.report j)) = false) :
    let report := L.report.trans (arenaTail n rounds extra)
    runLayered (L.circuit rounds) (Steane.spectatorAmplitude live x φ) =
      ∑ raw : Qubits s.outW.length,
        Steane.spectatorAmplitude live (Steane.replaceBits report x raw) (nativeChartResponse core s msg φ raw) := by
  intro report
  funext y
  exact (L.circuit_spectatorAmplitude rounds live core hCore hTapeOff hReportOff msg x φ hInput hScratch hReport y).trans
    (Steane.spectatorAmplitude_sum_record_apply live report hReportOff x y (nativeChartResponse core s msg φ)).symm

end QSampVerif.HNTest.NativeLabel.MarkedReplyPorts
