import Theorems.Lem_QSampVerif_NativeKeptSpectatorAmplitude
import Theorems.Lem_QSampVerif_NativeReplySpectatorAmplitude

set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 2400000

namespace QSampVerif.HNTest.NativeLabel.MarkedRuntimeAttempt

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout MarkedReplyPorts
open scoped BigOperators Classical

private theorem runLayered_record_sum {m : ℕ} {U : Type*} [Fintype U]
    (c : Layered m) (branch : U → QState m) :
    runLayered c (∑ u, branch u) = ∑ u, runLayered c (branch u) := by
  simpa only [nativeCircuitLinear_apply] using map_sum (nativeCircuitLinear c) branch Finset.univ

private theorem circuit_sum_of_stages {n rounds extra : ℕ} (A : MarkedRuntimeAttempt n rounds extra) (i : Fin rounds)
    {U V W : Type*} [Fintype U] [Fintype V] [Fintype W] (input : QState (arenaWidth n rounds extra))
    (first : U → QState (arenaWidth n rounds extra)) (kept : U → V → QState (arenaWidth n rounds extra))
    (second : U → V → W → QState (arenaWidth n rounds extra))
    (hFirst : runLayered (A.firstPorts.circuit rounds) input = ∑ u, first u)
    (hKeep : ∀ u, runLayered (placedCircuit (extra := extra) i A.second A.anchor) (runLayered A.formatRecord (first u)) =
      ∑ p, kept u p)
    (hSecond : ∀ u p, runLayered (A.secondPorts.circuit rounds) (kept u p) = ∑ v, second u p v) :
    runLayered (A.circuit i) input = ∑ u, ∑ p, ∑ v, second u p v := by
  let keptWord := placedCircuit (extra := extra) i A.second A.anchor
  let secondWord := A.secondPorts.circuit rounds
  let formatted := fun u => runLayered A.formatRecord (first u)
  let actualKept := fun u => runLayered keptWord (formatted u)
  calc
    _ = runLayered secondWord (runLayered keptWord (runLayered A.formatRecord (∑ u, first u))) :=
      (A.circuit_run i input).trans (congrArg (fun ψ => runLayered secondWord (runLayered keptWord (runLayered A.formatRecord ψ))) hFirst)
    _ = runLayered secondWord (runLayered keptWord (∑ u, formatted u)) :=
      congrArg (fun ψ => runLayered secondWord (runLayered keptWord ψ)) (runLayered_record_sum A.formatRecord first)
    _ = runLayered secondWord (∑ u, actualKept u) := congrArg (runLayered secondWord) (runLayered_record_sum keptWord formatted)
    _ = ∑ u, runLayered secondWord (actualKept u) := runLayered_record_sum secondWord actualKept
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      have h := congrArg (runLayered secondWord) (hKeep u)
      exact h.trans ((runLayered_record_sum secondWord (kept u)).trans
        (Finset.sum_congr rfl fun p _ => hSecond u p))

/-- An original recorded attempt has the literal first response, the
selected signed extraction, and the literal second response on every
refined history. The three history registers remain in the arena. -/
theorem circuit_spectatorAmplitude {n k rounds extra : ℕ} (A : MarkedRuntimeAttempt n rounds extra) (i : Fin rounds)
    (core : Fin n ↪ Fin k) (hMono : StrictMono core) (live : Fin k ↪ Fin (arenaWidth n rounds extra))
    (hCore : core.trans live = arenaCore n rounds extra) (used : Set (Fin rounds))
    (hLive : nativeArenaChartSupport live used) (hi : i ∉ used)
    (E : NativeArenaChartExtension core live ((defect n).data.trans (attemptPlacement n rounds extra i)))
    (msg₀ msg₁ : Str) (x : Qubits (arenaWidth n rounds extra)) (φ : QState k)
    (hFirst : A.firstPorts.Prepared rounds msg₀ x)
    (formatted : Qubits A.first.outW.length → Qubits (arenaWidth n rounds extra))
    (decoded : Qubits A.first.outW.length → DefectSetting)
    (selected : Qubits A.first.outW.length → MarkedContinuationSetting) :
    let e := attemptPlacement n rounds extra i
    let firstRaw := A.firstPorts.report.trans (arenaTail n rounds extra)
    let secondRaw := A.secondPorts.report.trans (arenaTail n rounds extra)
    let a := fun u => formatted u ∘ e
    let keptAt := fun u (p : Bool × Qubits 9) => Steane.replaceBits e (formatted u) (markedKeptRecord (a u) p.1 p.2)
    let firstState := fun u => nativeChartResponse core A.first msg₀ φ u
    let wideCore := core.trans (regularTagInputWire k)
    let reentered := fun u (p : Bool × Qubits 9) => nativeMarkedReentryBranch (placeSourceRound core A.second) A.anchor
      (decoded u) (a u ((defect n).record (.inl 0))) p.1 (selected u) p.2 (firstState u)
    (∀ u, runLayered A.formatRecord (Steane.spectatorAmplitude live (Steane.replaceBits firstRaw x u) (firstState u)) =
      Steane.spectatorAmplitude live (formatted u) (firstState u)) →
    (∀ u w, w ∉ Set.range (proverCore n) → w ∉ formatRecordWires n → a u w = false) →
    (∀ u j, j ∉ Set.range (regularTagInputWire n) → a u ((defect n).data j) = false) →
    (∀ u, a u ((defect n).record (.inl 0)) = true → ∀ q : (Fin 9 × Fin 3) ⊕ Fin 9,
      a u ((defect n).record (.inr q)) = defectRecordBit (decoded u) (.inr q)) →
    (∀ u, a u ∘ (continuation n).record = (selected u).record) →
    (∀ u p, A.secondPorts.Prepared rounds msg₁ (keptAt u p)) →
    runLayered (A.circuit i) (Steane.spectatorAmplitude live x φ) =
      ∑ u : Qubits A.first.outW.length, ∑ p : Bool × Qubits 9, ∑ v : Qubits A.second.outW.length,
        Steane.spectatorAmplitude E.ambient (Steane.replaceBits secondRaw (keptAt u p) v)
          (nativeChartResponse wideCore A.second msg₁ (reentered u p) v) := by
  intro e firstRaw secondRaw a keptAt firstState wideCore reentered hFormat hReady hChart hDecoded hSelected hSecond
  have hCarried : wideCore.trans E.ambient = arenaCore n rounds extra := by
    apply Function.Embedding.ext
    intro j
    exact (congrArg (fun f : Fin k ↪ Fin (arenaWidth n rounds extra) => f (core j)) E.carried).trans
      (congrArg (fun f : Fin n ↪ Fin (arenaWidth n rounds extra) => f j) hCore)
  have hTail := nativeArenaChartSupport_tail hLive
  have hWideTail := nativeArenaChartSupport_tail (E.support hLive)
  let afterFirst := fun u => Steane.spectatorAmplitude live (Steane.replaceBits firstRaw x u) (firstState u)
  let afterKeep := fun u p => Steane.spectatorAmplitude E.ambient (keptAt u p) (reentered u p)
  let afterSecond := fun u p v => Steane.spectatorAmplitude E.ambient (Steane.replaceBits secondRaw (keptAt u p) v)
    (nativeChartResponse wideCore A.second msg₁ (reentered u p) v)
  have hFirstRun : runLayered (A.firstPorts.circuit rounds) (Steane.spectatorAmplitude live x φ) = ∑ u, afterFirst u :=
    A.firstPorts.circuit_spectatorAmplitude_sum rounds live core hCore (fun _ => hTail _) (fun _ => hTail _)
      msg₀ x φ hFirst.1 hFirst.2.1 hFirst.2.2
  have hKeepRun (u : Qubits A.first.outW.length) :
      runLayered (placedCircuit (extra := extra) i A.second A.anchor) (runLayered A.formatRecord (afterFirst u)) =
        ∑ p, afterKeep u p :=
    (congrArg (runLayered (placedCircuit (extra := extra) i A.second A.anchor)) (hFormat u)).trans
      (placedCircuit_spectatorAmplitude_sum i A.second A.anchor core hMono live hCore used hLive hi E
        (formatted u) (firstState u) (hReady u) (hChart u) (decoded u) (hDecoded u) (selected u) (hSelected u))
  have hSecondRun (u : Qubits A.first.outW.length) (p : Bool × Qubits 9) :
      runLayered (A.secondPorts.circuit rounds) (afterKeep u p) = ∑ v, afterSecond u p v :=
    A.secondPorts.circuit_spectatorAmplitude_sum rounds E.ambient wideCore hCarried (fun _ => hWideTail _) (fun _ => hWideTail _)
      msg₁ (keptAt u p) (reentered u p) (hSecond u p).1 (hSecond u p).2.1 (hSecond u p).2.2
  change _ = ∑ u, ∑ p, ∑ v, afterSecond u p v
  exact circuit_sum_of_stages A i (Steane.spectatorAmplitude live x φ) afterFirst afterKeep afterSecond hFirstRun hKeepRun hSecondRun

end QSampVerif.HNTest.NativeLabel.MarkedRuntimeAttempt
