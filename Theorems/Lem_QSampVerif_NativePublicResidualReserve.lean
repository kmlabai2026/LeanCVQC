import Theorems.Lem_QSampVerif_NativePacketPublicContinuation
import Theorems.Lem_QSampVerif_NativeBlankRegister

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 8000

namespace QSampVerif.NativePacket.FixedPacketTest

open QAlgorithms QAlgorithms.Complexity

/-- Allocate clean physical work for a challenge continuation. The
original prepared prover and its input/output addresses retain their
positions, including repeated original first-response destinations. -/
def withReserve {n : ℕ} (T : FixedPacketTest n) (r : ℕ) : FixedPacketTest (n+r) :=
  let e := coreWire n r
  ⟨Steane.embedCircuit e T.prepare,
    ⟨T.first.inW.map e,Steane.embedCircuit e T.first.circ,T.first.outW.map e⟩,
    Steane.embedCircuit e T.effect,e T.answer⟩

theorem withReserve_packetSize {n : ℕ} (T : FixedPacketTest n) (r K C : ℕ) :
    (T.withReserve r).packetSize K C = T.packetSize K C := by
  change width K C (T.first.inW.map (coreWire n r)).length = _
  rw [List.length_map]

/-- The reserve is still exactly zero after executing the original
physical response, on each actual ciphertext challenge message. -/
theorem withReserve_first_state {n : ℕ} (T : FixedPacketTest n) (r : ℕ) (msg : Str) :
    let G := T.withReserve r
    runLayered G.first.circ (loadX G.first.inW msg (runLayered G.prepare (zeroState (n+r)))) =
      withPacket (runLayered T.first.circ (loadX T.first.inW msg (runLayered T.prepare (zeroState n))))
        (fun _ : Fin r => false) := by
  intro G
  let e := coreWire n r
  change runLayered (Steane.embedCircuit e T.first.circ) (loadX (T.first.inW.map e) msg
    (runLayered (Steane.embedCircuit e T.prepare) (zeroState (n+r)))) = _
  rw [← Steane.onRegister_zero e,Steane.run_onRegister,Steane.onRegister_loadX,Steane.run_onRegister,
    Steane.withPacket_zero_onRegister]

/-- The actual public encryption algorithm reaches the native suffix
with its allocated work bank clean and the secret-free packed challenge
available on the usual public packet wires. -/
theorem withReserve_publicPacketValue {n : ℕ} (T : FixedPacketTest n) (r K C : ℕ)
    (cont : Layered ((T.withReserve r).dataSize K C)) (observed : Fin ((T.withReserve r).dataSize K C)) (ek ct : Str) :
    let G := T.withReserve r
    let msg := padEnc (tup [ek,ct])
    let k := G.first.inW.length
    let bank := Steane.replaceBits (outputWire K C k) (initial K C k ek ct) (fun i => msg.getD i.val false)
    let data := runLayered T.first.circ (loadX T.first.inW msg (runLayered T.prepare (zeroState n)))
    G.publicPacketValue K C cont observed ek ct =
      ∑ x : Qubits (G.dataSize K C), if x observed then
        ‖runLayered cont (withPacket (withPacket data (fun _ : Fin r => false)) bank) x‖^2 else 0 := by
  intro G msg k bank data
  unfold publicPacketValue
  have h := withReserve_first_state T r msg
  dsimp only at h ⊢
  exact congrArg (fun ψ => ∑ x : Qubits (G.dataSize K C), if x observed then ‖runLayered cont (withPacket ψ bank) x‖^2 else 0) h

/-- Adding an arbitrary clean reserve changes the literal adversary's
wire size by its reserve count. The original fixed ciphertext loader
keeps the same gate bound for all opaque challenge choices. -/
theorem withReserve_publicCpaProver_size_le {n : ℕ} (T : FixedPacketTest n) (r K C : ℕ)
    (cont : Layered ((T.withReserve r).dataSize K C)) (observed : Fin ((T.withReserve r).dataSize K C))
    (reply : Str) :
    ((T.withReserve r).publicCpaProver K C cont observed reply).size ≤
      2*(T.proverSize K C reply+r)+2*(K+C)+reply.length+numInstr T.prepare+numInstr cont+
        ((K+1)*(C+1)*(T.first.inW.length*1902058)+responseLoadCost T.first.inW+numInstr T.first.circ)+1 := by
  let G := T.withReserve r
  have hWidth : G.proverSize K C reply = T.proverSize K C reply+r := by
    change (n+r)+(T.withReserve r).packetSize K C+reply.length = n+T.packetSize K C+reply.length+r
    rw [withReserve_packetSize]
    omega
  have hPrep : numInstr G.prepare = numInstr T.prepare := NativeRoutedLookup.embedCircuit_numInstr _ _
  have hFirst : numInstr G.first.circ = numInstr T.first.circ := NativeRoutedLookup.embedCircuit_numInstr _ _
  have hInput : G.first.inW.length = T.first.inW.length := List.length_map _
  have hLoader : responseLoadCost G.first.inW = responseLoadCost T.first.inW := responseLoadCost_map _ _
  have hResp := responseAny_numInstr_le G.first K C
  dsimp only at hResp
  have hRhs : (K+1)*(C+1)*(G.first.inW.length*1902058)+responseLoadCost G.first.inW+numInstr G.first.circ =
      (K+1)*(C+1)*(T.first.inW.length*1902058)+responseLoadCost T.first.inW+numInstr T.first.circ := by
    rw [hInput,hLoader,hFirst]
  have hSize := G.publicCpaProver_size_le K C cont observed reply
  rw [hWidth,hPrep] at hSize
  exact hSize.trans (Nat.add_le_add_right (Nat.add_le_add_left (hResp.trans_eq hRhs) _) 1)

end QSampVerif.NativePacket.FixedPacketTest
