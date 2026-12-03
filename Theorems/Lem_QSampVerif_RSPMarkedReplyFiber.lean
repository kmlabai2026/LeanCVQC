import Theorems.Lem_QSampVerif_NativeRuntimeResponse
import Theorems.Lem_QSampVerif_RSPMarkedPreparationRequest

set_option autoImplicit false
set_option maxRecDepth 5000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open NativePacket (coreWire packetWire withPacket)

/-- The Kraus state of the literal selected encrypted question uses exactly
the two fresh key/encryption coin amplitudes of the compiled experiment. -/
theorem compiledCHSHFirstState_eq_markedReply {S : QFHEScheme} {κ L bits n : ℕ}
    (first : RoundStep n) (request : RSPAttemptRequest) (reference : Question 9)
    (policy : SourceSubstitution SourceDefectFamily) (seed : RSPAttemptCoins S κ L bits)
    (input : QState n) (reply : Qubits first.outW.length) :
    let width := Question.frameWidth 9
    let q := (rspMarkedFirstQuestion request reference policy).fixedCode width
    let weight := ((2 : ℝ)^S.genCoins κ L)⁻¹ * ((2 : ℝ)^S.encCoins κ width)⁻¹
    compiledCHSHFirstState S κ L width first q input (seed.keygen, seed.encrypt, reply) =
      Complex.ofReal (Real.sqrt weight) • response (some first) (rspMarkedFirstPacket request reference policy seed) input reply := by
  dsimp only
  rfl

/-- A real marked source response can be placed among arbitrary previously
retained wires. On its raw-reply fiber the prover action and the selected
ciphertext are exactly the original fixed-round interface. -/
theorem placedRuntimeMarkedReply_fiber {S : QFHEScheme} {κ L bits n tape m : ℕ}
    (first : RoundStep n) (bank : MessageBank first.inW.length tape)
    (request : RSPAttemptRequest) (reference : Question 9)
    (policy : SourceSubstitution SourceDefectFamily) (seed : RSPAttemptCoins S κ L bits)
    (place : Fin (n + tape + first.outW.length) ↪ Fin m) (ambient : QState m) (x : Qubits m)
    (input : QState n) (coins : Qubits tape)
    (hInput : ∀ i, coins (bank.input i) = (padEnc (rspMarkedFirstPacket request reference policy seed)).getD i.val false)
    (hScratch : ∀ j, coins (bank.scratch j) = false)
    (hFiber : ∀ y, ambient (Steane.replaceBits place x y) = withPacket (withPacket input coins) (fun _ => false) y) :
    let point := x ∘ place
    let report := point ∘ packetWire (n + tape) first.outW.length
    let rest := point ∘ coreWire (n + tape) first.outW.length
    runLayered (Steane.embedCircuit place (runtimeRecord first bank)) ambient x =
      withPacket (response (some first) (rspMarkedFirstPacket request reference policy seed) input report) coins rest := by
  rw [Steane.runEmbedded_apply, funext hFiber]
  exact runtimeRecord_fiber first bank _ coins input hInput hScratch _

end QSampVerif.HNTest
