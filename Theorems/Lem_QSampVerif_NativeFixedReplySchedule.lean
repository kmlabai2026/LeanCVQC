import Theorems.Lem_QSampVerif_NativeAdaptiveScheduleCompiler
import Theorems.Lem_QSampVerif_NativeResponse

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

/-- With nonuniform fixed source and test coins, the original verifier
message is just a fixed packet. Its measured response uses one history
cell per report entry and no message-interpreter workspace. -/
def fixedReplyIntoTape {n tape : ℕ} (s : RoundStep n) (message : Str) (dst : Fin s.outW.length ↪ Fin tape) : Layered (n+tape) :=
  singletonLayers (Steane.embedCircuit (coreWire n tape) (s.nativeResponse message)++
    NativeWireGather.circuit (reportIntoTapeLayout s.outW dst))

theorem fixedReplyIntoTape_size {n tape : ℕ} (s : RoundStep n) (message : Str) (dst : Fin s.outW.length ↪ Fin tape) :
    numInstr (fixedReplyIntoTape s message dst) ≤ n+numInstr s.circ+s.outW.length := by
  have hApp {m : ℕ} (p q : Layered m) : numInstr (p++q) = numInstr p+numInstr q := by simp [numInstr]
  simp only [fixedReplyIntoTape,singletonLayers_numInstr,hApp,NativeRoutedLookup.embedCircuit_numInstr]
  exact Nat.add_le_add (s.nativeResponse_numInstr_le message) (reportIntoTape_cost s.outW dst)

/-- Each original raw response retains its exact physical projection and
all other tape positions. This identity holds for arbitrary input kets. -/
theorem fixedReplyIntoTape_sum {n tape : ℕ} (s : RoundStep n) (message : Str) (dst : Fin s.outW.length ↪ Fin tape)
    (a : Qubits tape) (hZero : ∀ i, a (dst i) = false) (ψ : QState n) :
    runLayered (fixedReplyIntoTape s message dst) (withPacket ψ a) =
      ∑ raw : Qubits s.outW.length, withPacket (response (some s) message ψ raw) (Steane.replaceBits dst a raw) := by
  have hApp {m : ℕ} (p q : Layered m) (φ : QState m) : runLayered (p++q) φ = runLayered q (runLayered p φ) := List.foldl_append
  rw [fixedReplyIntoTape,singletonLayers_run,hApp,NativePacket.withPacket_embed,s.nativeResponse_run,s.responseMatrix_mulVec]
  funext x
  rw [reportIntoTape_fiber s.outW dst _ a hZero x,Finset.sum_apply]
  let measured : Qubits s.outW.length := (x ∘ packetWire n tape) ∘ dst
  rw [Finset.sum_eq_single measured]
  · rfl
  · intro raw _ hRaw
    have he : x ∘ packetWire n tape ≠ Steane.replaceBits dst a raw := by
      intro ht
      apply hRaw
      funext i
      exact (Steane.replaceBits_inside dst a raw i).symm.trans ((congrFun ht (dst i)).symm)
    exact if_neg he
  · simp

namespace AdaptiveRawTape

variable {P : Prover} {tape : ℕ} (D : AdaptiveRawTape P tape)

/-- Fixed source replies use the same checked report clock as the later
adaptive controller, so their workspaces can share a single history. -/
noncomputable def compileFixedPresent (next : Transcript → Str) (initial : Qubits tape → Transcript)
    (blank : ℕ → Set (Fin tape)) (i : ℕ) (s : RoundStep P.n) (hs : P.steps[i]? = some s) (message : Str)
    (hReport : ∀ p, D.dst i s hs p ∈ blank i)
    (hFuture : ∀ j > i, ∀ p ∈ blank j, p ∉ Set.range (D.dst i s hs))
    (hInit : ∀ a b : Qubits tape, (∀ p, p ∉ Set.range (D.dst i s hs) → b p = a p) → initial b = initial a)
    (hMessage : ∀ a, next (D.replay next initial i a) = message) : D.CompiledRound next initial blank i (some s) where
  circuit := fixedReplyIntoTape s message (D.dst i s hs)
  valid := singletonLayers_layerOk _
  budget := P.n+numInstr s.circ+s.outW.length
  cost := fixedReplyIntoTape_size s message _
  run := by
    intro a hReady
    let dst := D.dst i s hs
    refine ⟨fun raw => Steane.replaceBits dst a raw,?_,?_⟩
    · intro raw
      have hOutside (p : Fin tape) (hp : p ∉ Set.range dst) : Steane.replaceBits dst a raw p = a p :=
        Steane.replaceBits_outside dst a raw p hp
      have hEarlier (j : ℕ) (hj : j < i) (prev : RoundStep P.n) (hp : P.steps[j]? = some prev) (p : Fin prev.outW.length) :
          a (D.dst j prev hp p) = a (D.dst j prev hp p) := rfl
      refine ⟨fun j hj p hp => (hOutside p (hFuture j (by omega) p hp)).trans (hReady j (by omega) p hp),?_⟩
      exact D.replay_record next initial i s hs a a raw (hInit _ _ hOutside) hEarlier
    · intro ψ
      rw [hMessage]
      exact fixedReplyIntoTape_sum s message dst a (fun p => hReady i le_rfl _ (hReport p)) ψ

end AdaptiveRawTape
end QSampVerif.NativeFixedTranscript
