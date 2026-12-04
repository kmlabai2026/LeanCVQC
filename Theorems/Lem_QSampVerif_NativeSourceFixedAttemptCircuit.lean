import Theorems.Lem_QSampVerif_NativeAdaptiveReportTape
import Theorems.Lem_QSampVerif_NativeSourceLiteralAttemptReplay
import Theorems.Lem_QSampVerif_NativePublicResidualPlacedSuffix

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativePacket
open scoped Classical

/-- Apply the literal response to a packet fixed by independent advice,
copying every raw reported bit onto its protected original row. -/
def nativeSourceFixedReply {n tape : ℕ} (s : RoundStep n) (message : Str) (dst : Fin s.outW.length ↪ Fin tape) :
    Layered (n+tape) :=
  Steane.embedCircuit (coreWire n tape) (s.nativeResponse message) ++
    NativeWireGather.circuit (reportIntoTapeLayout s.outW dst)

theorem nativeSourceFixedReply_run {n tape : ℕ} (s : RoundStep n) (message : Str) (dst : Fin s.outW.length ↪ Fin tape)
    (a : Qubits tape) (hDst : ∀ j, a (dst j) = false) (ψ : QState n) :
    runLayered (nativeSourceFixedReply s message dst) (withPacket ψ a) =
      ∑ raw : Qubits s.outW.length, withPacket (response (some s) message ψ raw) (Steane.replaceBits dst a raw) := by
  rw [nativeSourceFixedReply, show ∀ (U W : Layered (n+tape)) (φ : QState (n+tape)),
    runLayered (U++W) φ = runLayered W (runLayered U φ) from fun _ _ _ => List.foldl_append ..,withPacket_embed,s.nativeResponse_run]
  funext x
  rw [reportIntoTape_fiber s.outW dst _ a hDst x,Finset.sum_apply]
  let raw : Qubits s.outW.length := (x ∘ packetWire n tape) ∘ dst
  rw [Finset.sum_eq_single raw]
  · rw [s.responseMatrix_mulVec]
    rfl
  · intro r _ hr
    have hNe : x ∘ packetWire n tape ≠ Steane.replaceBits dst a r := by
      intro he
      apply hr
      funext j
      exact ((congrFun he (dst j)).trans (Steane.replaceBits_inside dst a r j)).symm
    simp only [withPacket,if_neg hNe]
  · simp

theorem nativeSourceFixedReply_valid {n tape : ℕ} (s : RoundStep n) (message : Str)
    (dst : Fin s.outW.length ↪ Fin tape) : ∀ l ∈ nativeSourceFixedReply s message dst, LayerOk l := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact NativeRoutedLookup.embedCircuit_valid _ _ (s.nativeResponse_layerOk message) l h
  · exact NativeWireGather.circuit_valid _ l h

theorem nativeSourceFixedReply_size {n tape : ℕ} (s : RoundStep n) (message : Str)
    (dst : Fin s.outW.length ↪ Fin tape) : numInstr (nativeSourceFixedReply s message dst) ≤ n+numInstr s.circ+s.outW.length := by
  have hApp (U W : Layered (n+tape)) : numInstr (U++W) = numInstr U+numInstr W := by simp [numInstr]
  rw [nativeSourceFixedReply,hApp,NativeRoutedLookup.embedCircuit_numInstr]
  exact Nat.add_le_add (s.nativeResponse_numInstr_le message) (reportIntoTape_cost s.outW dst)

/-- A previously written tape bit remains a control for the whole
response, provided it is outside the new raw reply destinations. -/
theorem nativeSourceFixedReply_preserves_tape {n tape : ℕ} (s : RoundStep n) (message : Str)
    (dst : Fin s.outW.length ↪ Fin tape) (p : Fin tape) (hp : p ∉ Set.range dst) :
    ∀ l ∈ nativeSourceFixedReply s message dst, ∀ g ∈ l, historyMixingWire g ≠ some (packetWire n tape p) := by
  intro l hl g hg hMix
  rcases List.mem_append.mp hl with h | h
  · obtain ⟨j,hj⟩ := embeddedSuffix_mixing_mem _ _ l h g hg _ hMix
    have hEq := congrArg Fin.val hj
    change j.val = n+p.val at hEq
    omega
  · let A := reportIntoTapeLayout s.outW dst
    change l ∈ NativeWireGather.circuit A at h
    rw [NativeWireGather.circuit_eq_templates] at h
    obtain ⟨j,_,h⟩ := List.mem_flatMap.mp h
    have hC : l ∈ [[Instr.cnot (A.input (s.outW.get j)) (A.output j) (A.disjoint _ _)]] := by
      simpa only [A,reportIntoTapeLayout,NativeWireGather.copyTemplate_embed] using h
    obtain rfl := List.mem_singleton.mp hC
    obtain rfl := List.mem_singleton.mp hg
    have he : packetWire n tape (dst j) = packetWire n tape p := Option.some.inj hMix
    exact hp ⟨j,(packetWire n tape).injective he⟩

/-- At an intervening test or surplus source attempt both original
responses run at their original offsets. Their raw results remain
distinct and all previous records stay on the same tape. -/
def nativeSourceFixedAttempt {S : QFHEScheme} {κ L bits tape : ℕ} (P : Prover) (k i : ℕ)
    (request : RSPAttemptRequest) (coins : RSPAttemptCoins S κ L bits)
    (firstRaw : Fin (nativeOriginalSourceStep P k i false).outW.length ↪ Fin tape)
    (secondRaw : Fin (nativeOriginalSourceStep P k i true).outW.length ↪ Fin tape) :
    Layered (nativeSourceWidth P.n k+tape) :=
  nativeSourceFixedReply (nativeOriginalSourceStep P k i false) (rspAttemptFirstPacket request coins) firstRaw ++
    nativeSourceFixedReply (nativeOriginalSourceStep P k i true) request.secondMessage secondRaw

/-- Each fixed pair of raw outcomes is the original unnormalized
quantum projection. The only summation in the circuit is over the
measured replies, since the independent key and encryption seeds
for this unretained call are fixed outside the comparison. -/
theorem nativeSourceFixedAttempt_run {S : QFHEScheme} {κ L bits tape : ℕ} (P : Prover) (k i : ℕ)
    (request : RSPAttemptRequest) (coins : RSPAttemptCoins S κ L bits)
    (firstRaw : Fin (nativeOriginalSourceStep P k i false).outW.length ↪ Fin tape)
    (secondRaw : Fin (nativeOriginalSourceStep P k i true).outW.length ↪ Fin tape)
    (a : Qubits tape) (hFirst : ∀ j, a (firstRaw j) = false) (hSecond : ∀ j, a (secondRaw j) = false)
    (hDisjoint : ∀ j, secondRaw j ∉ Set.range firstRaw) (ψ : QState (nativeSourceWidth P.n k)) :
    let first := nativeOriginalSourceStep P k i false
    let next := nativeOriginalSourceStep P k i true
    let message := rspAttemptFirstPacket request coins
    runLayered (nativeSourceFixedAttempt P k i request coins firstRaw secondRaw) (withPacket ψ a) =
      ∑ u : Qubits first.outW.length, ∑ v : Qubits next.outW.length,
        let φ := response (some next) request.secondMessage (response (some first) message ψ u) v
        withPacket φ (Steane.replaceBits secondRaw (Steane.replaceBits firstRaw a u) v) := by
  intro first next message
  let F := nativeSourceFixedReply first message firstRaw
  let B := nativeSourceFixedReply next request.secondMessage secondRaw
  change runLayered (F++B) (withPacket ψ a) = _
  rw [show runLayered (F++B) (withPacket ψ a) = runLayered B (runLayered F (withPacket ψ a)) from List.foldl_append ..]
  rw [show runLayered F (withPacket ψ a) = ∑ u : Qubits first.outW.length,
    withPacket (response (some first) message ψ u) (Steane.replaceBits firstRaw a u) from
    nativeSourceFixedReply_run first message firstRaw a hFirst ψ]
  rw [← nativeCircuitLinear_apply, map_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [nativeCircuitLinear_apply]
  exact nativeSourceFixedReply_run next request.secondMessage secondRaw _
    (fun j => (Steane.replaceBits_outside firstRaw a u (secondRaw j) (hDisjoint j)).trans (hSecond j)) _

end QSampVerif.HNTest.NativeLabel
