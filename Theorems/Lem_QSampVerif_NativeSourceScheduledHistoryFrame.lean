import Theorems.Lem_QSampVerif_NativeSourceScheduledFormatLayout
import Theorems.Lem_QSampVerif_RSPNativeScheduledFormatter
import Theorems.Lem_QSampVerif_NativeArenaAttemptRecord
import Theorems.Lem_QSampVerif_NativeReplySpectatorAmplitude

set_option autoImplicit false
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeMarkedKeepLayout MarkedReplyPorts NativeTapeTemplate
open Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

def scheduledHistoryTouched {rounds cap time bankWidth : ℕ} {f : Str → Str} (P : Prover) (base : ℕ)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap) :
    let extra := base+(2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    (Fin rounds → Fin bankWidth ↪ Fin (arenaWidth P.n rounds extra)) → Fin rounds → Set (Fin (arenaWidth P.n rounds extra)) :=
  fun banks i =>
    let extra := base+(2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let first := scheduledPorts (time := time) P base M hWidth i false
    let next := scheduledPorts (time := time) P base M hWidth i true
    nativeArenaAttemptTouched (attemptPlacement P.n rounds extra i) (banks i)
      (first.report.trans (arenaTail P.n rounds extra)) (next.report.trans (arenaTail P.n rounds extra))

theorem scheduledHistoryTouched_off_base {rounds cap time bankWidth : ℕ} {f : Str → Str} (P : Prover) (base : ℕ)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap)
    (work : Fin rounds → Fin bankWidth ↪ Fin base) (i : Fin rounds) (u : Fin base) (hu : u ∉ Set.range (work i)) :
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let e := markedFormatterBaseWire P.n rounds base reserved
    e u ∉ scheduledHistoryTouched (time := time) P base M hWidth (fun j => (work j).trans e) i := by
  intro reserved e
  let extra := base+reserved
  rintro (((⟨v,hv⟩ | ⟨v,hv⟩) | ⟨v,hv⟩) | ⟨v,hv⟩)
  · exact arenaTail_off_attempt P.n rounds extra i (coreWire base reserved u) ⟨v,hv⟩
  · exact hu ⟨v,e.injective hv⟩
  · exact scheduledReport_off_formatterBase (time := time) P base M hWidth i false v ⟨u,hv.symm⟩
  · exact scheduledReport_off_formatterBase (time := time) P base M hWidth i true v ⟨u,hv.symm⟩

theorem scheduledHistoryTouched_off_attempt {rounds cap time bankWidth : ℕ} {f : Str → Str} (P : Prover) (base : ℕ)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap)
    (work : Fin rounds → Fin bankWidth ↪ Fin base) (i j : Fin rounds) (hij : i ≠ j)
    (u : Fin (NativeMarkedKeepLayout.width P.n)) (hu : u ∉ Set.range (proverCore P.n)) :
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let extra := base+reserved
    let e := markedFormatterBaseWire P.n rounds base reserved
    attemptPlacement P.n rounds extra j u ∉
      scheduledHistoryTouched (time := time) P base M hWidth (fun k => (work k).trans e) i := by
  intro reserved extra e
  let p := scheduledPorts (time := time) P base M hWidth i false
  let q := scheduledPorts (time := time) P base M hWidth i true
  rintro (((⟨v,hv⟩ | ⟨v,hv⟩) | ⟨v,hv⟩) | ⟨v,hv⟩)
  · by_cases h : v ∈ Set.range (proverCore P.n)
    · obtain ⟨r,rfl⟩ := h
      exact hu ⟨r,(attemptPlacement P.n rounds extra j).injective
        ((attemptPlacement_core P.n rounds extra j r).trans ((attemptPlacement_core P.n rounds extra i r).symm.trans hv))⟩
    · exact attemptPlacement_disjoint_ancillas P.n rounds extra i j hij _ _ h hu hv
  · exact arenaTail_off_attempt P.n rounds extra j (coreWire base reserved (work i v)) ⟨u,hv.symm⟩
  · exact arenaTail_off_attempt P.n rounds extra j (p.report v) ⟨u,hv.symm⟩
  · exact arenaTail_off_attempt P.n rounds extra j (q.report v) ⟨u,hv.symm⟩

theorem scheduledHistoryTouched_off_reply {rounds cap time bankWidth : ℕ} {f : Str → Str} (P : Prover) (base : ℕ)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap)
    (work : Fin rounds → Fin bankWidth ↪ Fin base) (i j : Fin rounds) (hij : i ≠ j) (b : Bool) :
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let extra := base+reserved
    let e := markedFormatterBaseWire P.n rounds base reserved
    let ports := scheduledPorts (time := time) P base M hWidth j b
    ∀ u : Fin extra, arenaTail P.n rounds extra u ∈ Set.range (ports.placement rounds) →
      arenaTail P.n rounds extra u ∉ scheduledHistoryTouched (time := time) P base M hWidth (fun k => (work k).trans e) i := by
  intro reserved extra e ports u hu
  rintro (((⟨v,hv⟩ | ⟨v,hv⟩) | ⟨v,hv⟩) | ⟨v,hv⟩)
  · exact arenaTail_off_attempt P.n rounds extra i u ⟨v,hv⟩
  · exact scheduledPorts_off_formatterBase (time := time) P base M hWidth j b (work i v) (hv.symm ▸ hu)
  · exact scheduledRawReport_off_placedReply (time := time) P base M hWidth i j false b
      (fun h => hij (congrArg Prod.fst h)) v (hv.symm ▸ hu)
  · exact scheduledRawReport_off_placedReply (time := time) P base M hWidth i j true b
      (fun h => hij (congrArg Prod.fst h)) v (hv.symm ▸ hu)

theorem scheduledHistoryTouched_off_seed {rounds cap time : ℕ} {f : Str → Str} (P : Prover)
    (original K bits diagnosis continuation policy : ℕ)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap) :
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let _work := formatInBase original rounds K bits diagnosis continuation policy
    let bank := formatPlace P.n original rounds K bits diagnosis continuation policy reserved
    let place := initialPlace P.n original rounds K bits diagnosis continuation policy reserved
    ∀ j i, place j ∉ scheduledHistoryTouched (time := time) P base M hWidth bank i := by
  intro base reserved work bank place j i
  exact scheduledHistoryTouched_off_base (time := time) P base M hWidth work i
    (initialInBase original rounds K bits diagnosis continuation policy j)
    (initialInBase_off_formatInBase original rounds K bits diagnosis continuation policy i j)

/-- Carry the initialized seed, future work and future reply banks
from the chosen prepass basis through any recorded prefix. -/
theorem scheduledHistoryFrame_current {rounds cap time : ℕ} {f : Str → Str} (P : Prover)
    (original bits diagnosis continuation policy : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap)
    (i : Fin rounds) :
    let K := modes.length
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let extra := base+reserved
    let e := markedFormatterBaseWire P.n rounds base reserved
    let work := formatInBase original rounds K bits diagnosis continuation policy
    let bank := formatPlace P.n original rounds K bits diagnosis continuation policy reserved i
    let place := initialPlace P.n original rounds K bits diagnosis continuation policy reserved
    let touched := scheduledHistoryTouched (time := time) P base M hWidth (fun j => (work j).trans e)
    ∀ x y : Qubits (arenaWidth P.n rounds extra),
    (∀ u, (∀ j : Fin rounds, j < i → u ∉ touched j) → y u = x u) →
    (y ∘ place = x ∘ place) ∧ (y ∘ bank = x ∘ bank) ∧
      (∀ w, w ∉ Set.range (proverCore P.n) → y (attemptPlacement P.n rounds extra i w) = x (attemptPlacement P.n rounds extra i w)) ∧
      ∀ (b : Bool) (message : Str),
        (scheduledPorts (time := time) P base M hWidth i b).Prepared rounds message x →
        (scheduledPorts (time := time) P base M hWidth i b).Prepared rounds message y := by
  intro K base reserved extra e work bank place touched x y h
  refine ⟨funext (fun u => h _ (fun j _ => ?_)),funext (fun u => h _ (fun j hj => ?_)),fun w hw => h _ (fun j hj => ?_),?_⟩
  · exact scheduledHistoryTouched_off_base (time := time) P base M hWidth work j
      (initialInBase original rounds K bits diagnosis continuation policy u)
      (initialInBase_off_formatInBase original rounds K bits diagnosis continuation policy j u)
  · exact scheduledHistoryTouched_off_base (time := time) P base M hWidth work j (work i u)
      (fun h' => Set.disjoint_left.mp (formatInBase_disjoint original rounds K bits diagnosis continuation policy j i (ne_of_lt hj))
        h' ⟨u,rfl⟩)
  · exact scheduledHistoryTouched_off_attempt (time := time) P base M hWidth work j i (ne_of_lt hj) w hw
  · intro b message hReady
    let ports := scheduledPorts (time := time) P base M hWidth i b
    have hRead (u : Fin extra) (hu : arenaTail P.n rounds extra u ∈ Set.range (ports.placement rounds)) :
        y (arenaTail P.n rounds extra u) = x (arenaTail P.n rounds extra u) :=
      h _ (fun j hj => scheduledHistoryTouched_off_reply (time := time) P base M hWidth work j i (ne_of_lt hj) b u hu)
    exact ⟨fun j => (hRead _ ⟨_,ports.placement_tape rounds (ports.bank.input j)⟩).trans (hReady.1 j),
      fun j => (hRead _ ⟨_,ports.placement_tape rounds (ports.bank.scratch j)⟩).trans (hReady.2.1 j),
      fun j => (hRead _ ⟨_,ports.placement_report rounds j⟩).trans (hReady.2.2 j)⟩

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
