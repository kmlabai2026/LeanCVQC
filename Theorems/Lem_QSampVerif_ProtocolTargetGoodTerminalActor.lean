import Theorems.Lem_QSampVerif_ProtocolTargetGoodTerminalTranscript
import Theorems.Lem_QSampVerif_ProtocolTargetHonestActor

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 10300

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode TriorthogonalCCZ RealCompilerLayout NativeFixedTranscript
open scoped Classical
attribute [local irreducible] protocolScale

/-- At the terminal cut, the original target verifier's output is exactly
its strict decoder on the ordered raw packet. The prover may return
arbitrary report tails. The actual announcement, accepted original prefix,
and certified live decoder chart continue to come from the original actor. -/
theorem ProtocolTargetActualCallbacks.output_of_terminalReports
    {V prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {context bank retained seed hStep cStep hadamard ccz terminal : Str → Str} {capacity : Str → ℕ}
    (actual : ProtocolTargetActualCallbacks V prior Pprep context bank retained seed hStep cStep hadamard ccz terminal capacity)
    (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (tape : Str) (tr : Transcript) :
    let x := commonInput lam C
    let view := V.view x tape tr
    let start := prior.rounds x
    let complete := targetCompletedLogicalGates lam C (tr.length-start)
    let beginZ := protocolTargetTerminalStart start lam C
    let advance (tag : Bool) (payload table : Str) := targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
    let instructions := targetLiveCompiledInstructions lam C complete (tup [context view,retained view])
    let current := targetLiteralLive context retained seed hStep cStep V lam C tape tr complete
    let wires := targetTerminalWires lam C
    let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
    (prior.output (prior.view x tape (tr.take start))).isSome = true →
    (∀ pre : List (Bool × Str), pre <+: instructions →
      (encOpt (pre.foldl (targetLiveAdvance advance) (some (seed view)))).length ≤ capacity view) →
    ∀ (roster : List Str) (π : Equiv.Perm (Positions v)) (live : List Str)
      (place : Fin wires.length → Fin (3*7^v) → Fin (Pprep lam C).n)
      (keys : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
      (hLive : ∀ i : Fin wires.length, wires[i].val < live.length)
      (hRounds : beginZ+wires.length ≤ tr.length),
      current = some (tup live) →
      bank view = tup [wireList (List.ofFn (flatTrapPermutation π)),tup roster] →
      (∀ i : Fin wires.length, live[wires[i].val]'(hLive i) = targetLivePacket (place i) (keys wires[i])) →
      ∀ (raw : RegisterBasis v C.outW.length),
        (∀ j : Fin wires.length,
          let word := (tr[beginZ+j.val]'(by have := j.isLt; omega)).2.take (V.msgBound x)
          3*7^v ≤ word.length ∧ nativeRawPacket (reports := 1) (fun k => word.getD k.val false) 0 =
            raw (Fin.cast (targetTerminalWires_length lam C) j)) →
        ∀ b : Qubits C.outW.length, V.output view = some (List.ofFn b) ↔
          decodeRegisterZ v C.outW.length π (keys ∘ targetOutputSelection lam C h) raw = some b := by
  intro x view start complete beginZ advance instructions current wires v hPrior hCap
    roster π live place keys hLive hRounds hCurrent hBank hRows raw hRaw b
  have hOutput := (actual lam C tape tr hPrior hCap).2 roster π live place
    (fun j => keys wires[j]) hLive hRounds hCurrent hBank hRows
  exact targetGoodTerminal_originalDecoder_ofRawPacket lam C h π keys raw tr beginZ
    (V.msgBound x) hRounds _ hOutput hRaw b

end QSampVerif
