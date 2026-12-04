import Theorems.Lem_QSampVerif_NativePreparedFlagPlacement
import Theorems.Lem_QSampVerif_NativeMarkedPrefixCounterPorts
import Theorems.Lem_QSampVerif_RSPNativeCounterReadback

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 8800

namespace QSampVerif.HNTest.NativeLabel.MarkedRuntimeAttempt

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout HonestSourceEval
open Turing BoundedStackExecution E261Clock NativeIndependentPrefixes
open scoped Matrix

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The exact common-counter flag is a bounded native program on the
original occupied source prefix and preserves its whole payload effect. -/
theorem nativeMarkedCounterEvent_compiled {S : QFHEScheme} {n rounds extra seedWidth : ℕ} {f : Str → Str}
    (A : Fin rounds → MarkedRuntimeAttempt n rounds extra) (prepass : Layered (arenaWidth n rounds extra))
    (i : Fin rounds) (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode)
    (seed : Fin seedWidth ↪ Fin extra) (marks : Fin modes.length → Fin extra) (zero : Fin extra) (code input : Str)
    (V : ClassicalVerifier) (hClip : V.msgBound input = clip)
    (tape : Qubits (arenaWidth n rounds extra) → RSPMarkedTape modes.length)
    (target : SourceCounters i.val modes.length d)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (cap time : ℕ) :
    let prefixWord := prefixCircuit A prepass i.val
    let word := markedPrefixCounterWord A i.val C₀ d κ L bits clip modes seed marks zero code input
    let out (c : SourceCounters i.val modes.length d) :=
      rspMarkedCounterWord (min modes.length c.keeps.val) c.tests.val c.wins.val c.marks.val c.failures.val c.aborted
    let decode := sourceFirstDecoder code
    let X := nativeMarkedRunTrajectory (S := S) A prepass decode C₀ d κ L bits clip modes seed tape
    M.time.eval word.length ≤ time → word.length + time * pushMax M.tm.m ≤ cap →
    12*i.val + 2*(modes.length+d) + 12 ≤ cap → 0 < X.mass i.val target →
    (∀ x, prefixState A prepass i.val x ≠ 0 → f (instantiate x word) = out (X.counts i.val x)) →
    ∃ (width : ℕ) (program : Layered width) (placed : Fin n ↪ Fin width) (event : Fin width),
      (∀ j, placed j ≠ event) ∧
      (∀ effect : Matrix (Qubits n) (Qubits n) ℂ,
        acceptedEffect placed event (runLayered program (zeroState width)) effect =
          X.counterEffect i.val target (arenaCore n rounds extra) effect) ∧
      sourcePrefixBudget (A i).first (A i).second program ≤ sourcePrefixBudget (A i).first (A i).second prefixWord +
        (Padded.width M.toTM2ComputableAux cap time + (3+(2*cap+2))) +
        (4*cap + numInstr (Padded.circuit M.toTM2ComputableAux cap time) + (2 + 35*(126*(2*cap+1)+92))) := by
  intro prefixWord word out decode X hTime hCap hBound hPositive hOutput
  let area := arenaWidth n rounds extra
  let width := Padded.width M.toTM2ComputableAux cap time
  let P := appendedProgramFlagProgram area width cap
  let F := appendedProgramFlagLayout (tape := area) (Padded.outputWire M.toTM2ComputableAux cap time) (out target)
  let program := markedCounterEventCircuit A prepass i.val M cap time P F word
  let payload := arenaCore n rounds extra
  let placed := payload.trans P.source
  obtain ⟨hZeroWork,hFlagsWork,hTargetWork,hZeroSource,hFlagsSource,hTargetSource⟩ :=
    appendedProgramFlag_off (tape := area) (Padded.outputWire M.toTM2ComputableAux cap time) (out target)
  have hDisjoint (j : Fin n) : placed j ≠ F.target := fun h => hTargetSource ⟨payload j,h⟩
  have hClock : target.tests.val + target.keeps.val = i.val :=
    nativeMarkedRun_commonEvent_clock A prepass i.val decode C₀ d κ L bits clip modes seed tape target _ hPositive le_rfl
  have hOutput' (x : Qubits area) (hx : prefixState A prepass i.val x ≠ 0) :
      let coins := fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (x ∘ arenaTail n rounds extra ∘ seed))
      let log := rspIndexedLog decode C₀ d modes coins (rawReply A clip x) i.val
      let c := nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape i.val x
      f (instantiate x word) = rspMarkedCounterWord log.retained.length log.tests log.wins c.marks.val c.failures.val c.aborted := by
    intro coins log c
    obtain ⟨_,hTests,hWins,hKeeps⟩ := rspIndexedMarkedCounters_log decode C₀ d modes coins (rawReply A clip x)
      (tape x) (fun j => !goodHistoryRead x j) (outcomeRead x .expectedBad) i.val
    change c.tests.val = log.tests at hTests
    change c.wins.val = log.wins at hWins
    change log.retained.length = min modes.length c.keeps.val at hKeeps
    rw [hKeeps,← hTests,← hWins]
    exact hOutput x hx
  have hFit (x : Qubits area) (hx : prefixState A prepass i.val x ≠ 0) : (f (instantiate x word)).length ≤ cap := by
    rw [hOutput x hx]
    exact (rspMarkedCounterWord_of_counts_length_le (X.counts i.val x)).trans hBound
  have hGoal : (out target).length ≤ cap := (rspMarkedCounterWord_of_counts_length_le target).trans hBound
  have hEffect (effect : Matrix (Qubits n) (Qubits n) ℂ) :
      acceptedEffect placed F.target (runLayered program (zeroState _)) effect = X.counterEffect i.val target payload effect :=
    markedCounterEventCircuit_acceptedEffect A prepass i.val M cap time P F word decode C₀ d κ L bits clip modes seed tape
      target hClock payload (markedPrefixCounterWord_payload_free A i.val C₀ d κ L bits clip modes seed marks zero code input V hClip)
      (appendedProgramFlag_pattern (tape := area) (Padded.outputWire M.toTM2ComputableAux cap time) (out target))
      hZeroWork hFlagsWork hTargetWork hZeroSource hFlagsSource hTargetSource hTime hCap hFit hGoal hOutput' effect
  have hLen : F.pattern.length = 2*cap := List.length_ofFn
  have hCode := programFlagCircuit_numInstr_le M cap time P F word
  rw [hLen] at hCode
  have hSize : numInstr program ≤ numInstr prefixWord +
      (4*cap + numInstr (Padded.circuit M.toTM2ComputableAux cap time) + (2+35*(126*(2*cap+1)+92))) := by
    unfold program markedCounterEventCircuit
    rw [singletonLayers_numInstr,show ∀ u v : Layered (programFlagWidth area width cap), numInstr (u++v) =
      numInstr u + numInstr v from fun _ _ => by simp [numInstr],NativeRoutedLookup.embedCircuit_numInstr]
    exact Nat.add_le_add_left hCode _
  refine ⟨_,program,placed,F.target,hDisjoint,hEffect,?_⟩
  simp only [sourcePrefixBudget,programFlagWidth]
  omega

end QSampVerif.HNTest.NativeLabel.MarkedRuntimeAttempt
