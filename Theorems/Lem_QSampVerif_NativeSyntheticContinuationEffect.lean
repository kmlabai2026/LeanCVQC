import Theorems.Lem_QSampVerif_NativeAcceptingSuffixCongruence
import Theorems.Lem_QSampVerif_NativeAdaptiveTerminalProgram
import Theorems.Lem_QSampVerif_NativeSharedHonestEvents

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7300

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Turing
open NativeEvalProgram IndependentEnsembleHybrid
open BoundedStackExecution E261Clock NativeTapeTemplate NativePacket
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The terminal controller can read the ordinary accepted output code
while leaving the rejection code outside every accepted event. -/
def packedAcceptedEvent (word : Str) (event : Finset Str) : Bool :=
  word.getD 0 false && decide (word.drop 1 ∈ event)

theorem packedAcceptedEvent_encOpt (o : Option Str) (event : Finset Str) :
    packedAcceptedEvent (encOpt o) event = acceptedEvent o event := by
  cases o <;> simp [packedAcceptedEvent,encOpt,acceptedEvent]

/-- Exact replacement of a guarded adaptive verifier suffix by a
compiled synthetic callback. The output event tests the same encoded
sample, and all original prover instructions remain in the same order. -/
theorem adaptiveEffect_packedSynthetic_eq (P : Prover) (originalNext synthetic : Transcript → Str)
    (originalOutput : Transcript → Option Str) (packed : Transcript → Str) (event : Finset Str)
    (i k : ℕ) (left right : Transcript)
    (hSend : ∀ tail : Transcript, tail.length < k →
      (∃ extra : Transcript, (tail++extra).length = k ∧ (originalOutput (left++tail++extra)).isSome = true) →
      originalNext (left++tail) = synthetic (right++tail))
    (hOutput : ∀ tail : Transcript, tail.length = k → packed (right++tail) = encOpt (originalOutput (left++tail))) :
    adaptiveEffect P originalNext (fun tr => acceptedEvent (originalOutput tr) event) i k left =
      adaptiveEffect P synthetic (fun tr => packedAcceptedEvent (packed tr) event) i k right := by
  apply adaptiveEffect_congr_accepting_suffix
  · intro tail hLen ⟨extra,hComplete,hEvent⟩
    refine hSend tail hLen ⟨extra,hComplete,?_⟩
    cases h : originalOutput (left++tail++extra)
    · rw [h] at hEvent
      simp only [acceptedEvent,Option.map_none,Option.getD_none,Bool.false_eq_true] at hEvent
    · rfl
  · intro tail hLen
    rw [hOutput tail hLen,packedAcceptedEvent_encOpt]

/-- A native compiled schedule ending in the packed-output event flag
has the exact original acceptance probability on every incoming ket,
including one entangled with the prover's other live registers. -/
theorem AdaptiveTapeSchedule.circuit_terminal_packedSynthetic {P : Prover} {tape width : ℕ}
    (T : AdaptiveTapeSchedule P tape) (originalNext : Transcript → Str)
    (originalOutput : Transcript → Option Str) (packed : Transcript → Str) (event : Finset Str)
    (i k : ℕ) (left : Transcript) (a : Qubits tape) (hReady : T.ready i a) (ψ : QState P.n)
    (hSend : ∀ tail : Transcript, tail.length < k →
      (∃ extra : Transcript, (tail++extra).length = k ∧ (originalOutput (left++tail++extra)).isSome = true) →
      originalNext (left++tail) = T.next (T.read i a++tail))
    (hOutput : ∀ tail : Transcript, tail.length = k → packed (T.read i a++tail) = encOpt (originalOutput (left++tail)))
    {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (cap t : ℕ) (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t)) (w : Template width)
    (hCapPos : 0 < cap) (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap)
    (hFresh : ∀ b, T.ready (i+k) b → ∀ j, b (L.work j) = false)
    (hInput : ∀ b, T.ready (i+k) b → f (instantiate (b ∘ L.source) w) =
      [packedAcceptedEvent (packed (T.read (i+k) b)) event])
    (hKeep : ∀ b z, T.read (i+k) (Steane.replaceBits L.work b z) = T.read (i+k) b) :
    runFrom (party originalNext (fun tr => acceptedEvent (originalOutput tr) event)) P (some [true]) i k left ψ =
      ∑ x : Qubits (P.n+tape), if x (packetWire P.n tape (terminalAnswer M cap t L hCapPos)) then
        ‖runLayered (T.circuit i k ++ Steane.embedCircuit (packetWire P.n tape) (programCircuit M cap t L w))
          (withPacket ψ a) x‖^2 else 0 := by
  let check (tr : Transcript) := packedAcceptedEvent (packed tr) event
  have hEffect := adaptiveEffect_packedSynthetic_eq P originalNext T.next originalOutput packed event i k left (T.read i a) hSend hOutput
  have hRun := T.circuit_terminal_flag M i k a hReady ψ check cap t L w hCapPos hTime hCap hFresh hInput hKeep
  have hSame : runFrom (party T.next check) P (some [true]) i k (T.read i a) ψ =
      runFrom (adaptiveParty T.next (fun h => some [check h])) P (some [true]) i k (T.read i a) ψ := rfl
  rw [← hRun,← hSame,runFrom_eq_adaptiveEffect,runFrom_eq_adaptiveEffect]
  exact congrArg (fun E => (quad E ψ).re) hEffect

end QSampVerif.NativeFixedTranscript
