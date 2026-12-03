import Theorems.Lem_QSampVerif_NativeForgottenReport
import Theorems.Lem_QSampVerif_NativeSourceSuffixFiber
import Theorems.Lem_QSampVerif_NativeResponse

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7200

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity NativeForgottenReport

/-- Execute the original Bell reply on the exact loaded message, then
record all its measured bits in their original order. This handles
arbitrary repeated prover input or output destinations. -/
def recordFixedReply {n : ℕ} (s : RoundStep n) (msg : Str) : Layered (n+s.outW.length) :=
  Steane.embedCircuit (dataWire n s.outW.length) (s.nativeResponse msg)++NativeForgottenReport.copyReport s.outW

theorem recordFixedReply_size_le {n : ℕ} (s : RoundStep n) (msg : Str) :
    numInstr (recordFixedReply s msg) ≤ n+numInstr s.circ+s.outW.length := by
  unfold recordFixedReply
  have hAppend {m : ℕ} (a b : Layered m) : numInstr (a++b) = numInstr a+numInstr b := by simp [numInstr]
  rw [hAppend,NativeRoutedLookup.embedCircuit_numInstr]
  exact Nat.add_le_add (s.nativeResponse_numInstr_le msg) (copyReport_gate_count s.outW)

/-- The coherent copy of the Bell reply separates the exact projected
original post-Bell states without dividing by their probabilities. -/
theorem recordFixedReply_fiber {n : ℕ} (s : RoundStep n) (msg : Str) (ψ : QState n)
    (x : Qubits (n+s.outW.length)) :
    runLayered (recordFixedReply s msg) (freshReport s.outW ψ) x =
      response (some s) msg ψ (x ∘ reportWire n s.outW.length) (x ∘ dataWire n s.outW.length) := by
  unfold recordFixedReply
  rw [show runLayered (Steane.embedCircuit (dataWire n s.outW.length) (s.nativeResponse msg)++NativeForgottenReport.copyReport s.outW)
        (freshReport s.outW ψ) = runLayered (NativeForgottenReport.copyReport s.outW)
        (runLayered (Steane.embedCircuit (dataWire n s.outW.length) (s.nativeResponse msg)) (freshReport s.outW ψ))
        from List.foldl_append]
  have hFresh (φ : QState n) : freshReport s.outW φ = NativePacket.withPacket φ (fun _ => false) := by
    funext y
    unfold freshReport NativePacket.withPacket
    exact if_congr (Iff.symm funext_iff) rfl rfl
  rw [hFresh,show dataWire n s.outW.length = NativePacket.coreWire n s.outW.length from rfl,
    NativePacket.withPacket_embed,← hFresh,s.nativeResponse_run,s.responseMatrix_mulVec]
  simpa only [show dataWire n s.outW.length = NativePacket.coreWire n s.outW.length from rfl,runWithForgottenReport,Steane.embedCircuit,List.map_nil,List.append_nil,response,runLayered,List.foldl_nil]
    using runWithForgottenReport_fiber s.outW [] (runLayered s.circ (loadX s.inW (padEnc msg) ψ)) x

/-- A fixed Bell response can be placed into any disjoint register
chart. Each spectator fiber keeps the original prover's quantum state
and the exact ordered Bell sample. -/
theorem recordFixedReply_placed_fiber {n m : ℕ} (s : RoundStep n) (e : Fin (n+s.outW.length) ↪ Fin m)
    (msg : Str) (ψ : QState m) (x : Qubits m) (φ : QState n)
    (hInit : ∀ y, ψ (Steane.replaceBits e x y) = freshReport s.outW φ y) :
    let y := x ∘ e
    runLayered (Steane.embedCircuit e (recordFixedReply s msg)) ψ x =
      response (some s) msg φ (y ∘ reportWire n s.outW.length) (y ∘ dataWire n s.outW.length) := by
  intro y
  rw [Steane.runEmbedded_apply,funext hInit]
  exact recordFixedReply_fiber s msg φ y

end QSampVerif.NativeFixedTranscript
