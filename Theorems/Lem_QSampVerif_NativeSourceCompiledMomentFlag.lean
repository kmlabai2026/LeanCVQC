import Theorems.Lem_QSampVerif_NativeSourceCounterEventCompilation
import Theorems.Lem_QSampVerif_NativeSourceHistoryMomentCertificate

set_option autoImplicit false
set_option maxRecDepth 11800
set_option maxHeartbeats 3450000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeMarkedKeepLayout MarkedRuntimeAttempt HonestSourceEval
open NativeTapeTemplate NativeIndependentPrefixes Turing BoundedStackExecution E261Clock
open scoped BigOperators Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The two measured effect laws and the compiled common counter flag
give a certificate with the actual native prefix resource bound. -/
theorem nativeSourceCompiledMomentFlag {S : QFHEScheme} {rounds extra seedWidth bits : ℕ} {f : Str → Str}
    (P : Prover) (A : Fin rounds → MarkedRuntimeAttempt P.n rounds extra) (prepass : Layered (arenaWidth P.n rounds extra))
    (i : Fin rounds) (C₀ d κ L clip : ℕ) (modes : List RSPComputationMode)
    (seed : Fin seedWidth ↪ Fin extra) (marks : Fin modes.length → Fin extra) (zero : Fin extra) (code input : Str)
    (V : ClassicalVerifier) (hClip : V.msgBound input = clip)
    (tape : Qubits (arenaWidth P.n rounds extra) → RSPMarkedTape modes.length)
    (c : SourceCounters i.val modes.length d)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (cap time : ℕ)
    (anchor : Fin rounds → Fin 9) (hFirst : (A i).first = markedOriginalStep P (2*i.val))
    (hSecond : (A i).second = markedOriginalStep P (2*i.val+1)) :
    let prefixWord := prefixCircuit A prepass i.val
    let word := markedPrefixCounterWord A i.val C₀ d κ L bits clip modes seed marks zero code input
    let out (x : SourceCounters i.val modes.length d) :=
      rspMarkedCounterWord (min modes.length x.keeps.val) x.tests.val x.wins.val x.marks.val x.failures.val x.aborted
    let decode := sourceFirstDecoder code
    let X := nativeMarkedRunTrajectory (S := S) A prepass decode C₀ d κ L bits clip modes seed tape
    let payload := arenaCore P.n rounds extra
    let q := (rspKeepThreshold C₀ modes.length d bits : ℝ)/(2 : ℝ)^bits
    let r := (d : ℝ)/(2*modes.length)
    let mark := FiniteDyadicRounding.law (2^bits) (sourceMarkCoin r) false true
    q ∈ Set.Ioo 0 1 →
    M.time.eval word.length ≤ time → word.length + time * pushMax M.tm.m ≤ cap →
    12*i.val + 2*(modes.length+d) + 12 ≤ cap → 0 < X.mass i.val c →
    (∀ x, prefixState A prepass i.val x ≠ 0 → f (instantiate x word) = out (X.counts i.val x)) →
    X.tagMass i.val c .testWin = (1-q) * (X.counterEffect i.val c payload
      (sampledSourceWinEffect S κ L (bits+120) (A i).first (A i).second decode)).re →
    X.tagMass i.val c .keepFailure = q * ∑ a : SourceFailureChoice bits, sourceFailureChoiceWeight bits a *
      (if sourceFailureChoiceActive c a then mark * (X.counterEffect i.val c payload
        (sourceFailureChoiceEffect S P d κ L modes code anchor i c a)).re else 0) →
    ∃ cert : SourceCounterEventMixtureCircuit S κ L bits r (X.mass i.val c) (X.winRate q i.val c) (X.failureRate q i.val c),
      sourcePrefixBudget cert.base.first cert.base.second cert.base.program ≤ sourcePrefixBudget (A i).first (A i).second prefixWord +
        (Padded.width M.toTM2ComputableAux cap time + (3+(2*cap+2))) +
        (4*cap + numInstr (Padded.circuit M.toTM2ComputableAux cap time) + (2 + 35*(126*(2*cap+1)+92))) := by
  intro prefixWord word out decode X payload q r mark hq hTime hCap hBound hMass hOutput hWin hFailure
  obtain ⟨width,program,placed,event,hDisjoint,hEffect,hBudget⟩ :=
    nativeMarkedCounterEvent_compiled (S := S) A prepass i C₀ d κ L bits clip modes seed marks zero code input V hClip
      tape c M cap time hTime hCap hBound hMass hOutput
  have hExactWin : X.tagMass i.val c .testWin = (1-q) * (X.counterEffect i.val c payload
      (sampledSourceWinEffect S κ L (bits+120) (markedOriginalStep P (2*i.val)) (markedOriginalStep P (2*i.val+1)) decode)).re := by
    rwa [hFirst,hSecond] at hWin
  let D := nativeSourceHistoryMomentCertificate (bits := bits) P C₀ d κ L modes code anchor i c X payload placed event
    hDisjoint program hEffect hMass hq hExactWin hFailure
  refine ⟨D,?_⟩
  change sourcePrefixBudget (markedOriginalStep P (2*i.val)) (markedOriginalStep P (2*i.val+1)) program ≤ _
  rw [← hFirst,← hSecond]
  exact hBudget

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
