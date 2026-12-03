import Theorems.Lem_QSampVerif_NativePacketCpaRounds

set_option autoImplicit false

namespace QSampVerif.NativePacket.FixedPacketTest

open QAlgorithms QAlgorithms.Complexity

private theorem publicAppend_run {m : ℕ} (a b : Layered m) (φ : QState m) :
    runLayered (a ++ b) φ = runLayered b (runLayered a φ) := List.foldl_append

private def publicReplyBits (reply : Str) : Qubits reply.length := fun i => reply.getD i.val false

private def publicReported {n : ℕ} (T : FixedPacketTest n) (K C : ℕ) (reply : Str) :
    Qubits (T.replyWires K C reply).length :=
  fun i => reply.getD i.val false

variable {n : ℕ}
variable (T : FixedPacketTest n) (K C : ℕ)
variable (cont : Layered (T.dataSize K C)) (observed : Fin (T.dataSize K C))

/-- After the original response, the continuation may still read the
opaque encryption key, the challenge ciphertext, and the framed packet.
The prover's response has already been performed on its original wires. -/
def publicDecisionRound (reply : Str) : RoundStep (T.proverSize K C reply) :=
  let place := coreWire (T.dataSize K C) reply.length
  { T.decisionRound K C reply with
    circ := singletonLayers (Steane.embedCircuit place (responseAny T.first K C ++ cont))
    outW := [place observed] }

def publicCpaProver (reply : Str) : Prover :=
  ⟨T.proverSize K C reply, [T.initialRound K C reply, T.publicDecisionRound K C cont observed reply]⟩

theorem publicCpaProver_valid (reply : Str) : (T.publicCpaProver K C cont observed reply).Valid := by
  intro s hs
  change s ∈ [T.initialRound K C reply, T.publicDecisionRound K C cont observed reply] at hs
  rcases List.mem_cons.mp hs with h | h
  · subst s
    exact T.cpaProver_valid K C reply _ (List.mem_cons_self)
  · have h' := List.mem_singleton.mp h
    subst s
    have hInput := (T.cpaProver_valid K C reply (T.decisionRound K C reply)
      (List.mem_cons_of_mem _ (List.mem_singleton_self _))).1
    exact ⟨hInput,List.nodup_singleton _,singletonLayers_layerOk _⟩

/-- Born readout for the actual full public-packet experiment on one
encryption key and challenge ciphertext. -/
noncomputable def publicPacketValue (ek ct : Str) : ℝ :=
  let k := T.first.inW.length
  let msg := padEnc (tup [ek,ct])
  let bank := Steane.replaceBits (outputWire K C k) (initial K C k ek ct) (fun i => msg.getD i.val false)
  let incoming := runLayered T.prepare (zeroState n)
  let ψ := runLayered T.first.circ (loadX T.first.inW msg incoming)
  ∑ x : Qubits (T.dataSize K C), if x observed then ‖runLayered cont (withPacket ψ bank) x‖ ^ 2 else 0

theorem publicDecisionRound_run (reply ek ct : Str) (hK : ek.length ≤ K) (hC : ct.length ≤ C) :
    let φ := runLayered T.prepare (zeroState n)
    finalResponseOne (T.publicDecisionRound K C cont observed reply) ct
      (withPacket (withPacket φ (initial K C T.first.inW.length ek [])) (publicReplyBits reply)) =
      T.publicPacketValue K C cont observed ek ct := by
  let inW := ((cipherWires K C T.first.inW.length).map (packetWire n (T.packetSize K C))).map
    (coreWire (T.dataSize K C) reply.length)
  let code := singletonLayers (Steane.embedCircuit (coreWire (T.dataSize K C) reply.length) (responseAny T.first K C ++ cont))
  change finalResponseOne ⟨inW,code,[coreWire (T.dataSize K C) reply.length observed]⟩ ct _ = _
  dsimp only [inW,code]
  rw [finalResponseOne_singleton,singletonLayers_run,withPacket_load_core,withPacket_load,initial_add_cipher,withPacket_embed]
  let d := T.dataSize K C
  let φ := runLayered T.prepare (zeroState n)
  let a := initial K C T.first.inW.length ek ct
  change (∑ x : Qubits (d + reply.length), if (x ∘ coreWire d reply.length) observed then
    ‖withPacket (runLayered (responseAny T.first K C ++ cont) (withPacket φ a)) (publicReplyBits reply) x‖ ^ 2 else 0) = _
  rw [withPacket_event _ _ (fun x : Qubits d => x observed),publicAppend_run]
  have h := responseAny_run T.first φ ek ct hK hC
  dsimp only at h
  rw [h]
  rfl

theorem publicCpaProver_packetValue (reply ek ct : Str) (hK : ek.length ≤ K) (hC : ct.length ≤ C) :
    let s := T.initialRound K C reply
    let t := T.publicDecisionRound K C cont observed reply
    (∑ a : Qubits s.outW.length, finalResponseOne t ct
      (project s.outW a (runLayered s.circ (loadX s.inW (padEnc ek) (zeroState (T.proverSize K C reply)))))) =
        T.publicPacketValue K C cont observed ek ct := by
  classical
  let φ := withPacket (runLayered T.prepare (zeroState n)) (initial K C T.first.inW.length ek [])
  let t := T.publicDecisionRound K C cont observed reply
  dsimp only
  rw [T.initialRound_run K C reply ek]
  change (∑ a : Qubits (T.replyWires K C reply).length,
    finalResponseOne t ct (project (T.replyWires K C reply) a (withPacket φ (publicReplyBits reply)))) = _
  rw [Finset.sum_eq_single (T.publicReported K C reply)]
  · rw [show project (T.replyWires K C reply) (T.publicReported K C reply) (withPacket φ (publicReplyBits reply)) = _ from
      (project_fixedPacket (p := reply.length) φ reply (T.publicReported K C reply)).trans (if_pos rfl)]
    exact T.publicDecisionRound_run K C cont observed reply ek ct hK hC
  · intro a _ ha
    rw [show project (T.replyWires K C reply) a (withPacket φ (publicReplyBits reply)) = 0 from
      (project_fixedPacket (p := reply.length) φ reply a).trans (if_neg ha)]
    exact finalResponseOne_zero_input t ct
  · simp

theorem publicCpaProver_size_le (reply : Str) :
    (T.publicCpaProver K C cont observed reply).size ≤
      2 * T.proverSize K C reply + 2 * (K + C) + reply.length +
        numInstr T.prepare + numInstr cont + numInstr (responseAny T.first K C) + 1 := by
  have hSize := T.cpaProver_size_le K C reply
  have hApp {m : ℕ} (u v : Layered m) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
  let original := T.decisionRound K C reply
  let altered := T.publicDecisionRound K C cont observed reply
  have hCirc : numInstr altered.circ + numInstr T.effect = numInstr original.circ + numInstr cont := by
    let place := coreWire (T.dataSize K C) reply.length
    let base := responseAny T.first K C
    let effect := Steane.embedCircuit (coreWire n (T.packetSize K C)) T.effect
    change numInstr (singletonLayers (Steane.embedCircuit place (base ++ cont))) + numInstr T.effect =
      numInstr (singletonLayers (Steane.embedCircuit place (base ++ effect))) + numInstr cont
    simp only [singletonLayers_numInstr,hApp,NativeRoutedLookup.embedCircuit_numInstr,effect]
    omega
  have hSizes : (T.publicCpaProver K C cont observed reply).size + numInstr T.effect =
      (T.cpaProver K C reply).size + numInstr cont := by
    change _ = (⟨T.proverSize K C reply,[T.initialRound K C reply,original]⟩ : Prover).size + _
    change (⟨T.proverSize K C reply,[T.initialRound K C reply,altered]⟩ : Prover).size + _ = _
    have hi : altered.inW = original.inW := rfl
    have ho : altered.outW.length = original.outW.length := rfl
    simp only [Prover.size,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hi,ho]
    omega
  omega

noncomputable def publicEncryptedPacketValue (S : QFHEScheme) (κ L ℓ : ℕ) (q : Str) : ℝ :=
  ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
    let keys := S.gen κ L (List.ofFn g)
    ((2 : ℝ) ^ S.encCoins κ ℓ)⁻¹ * ∑ e : Qubits (S.encCoins κ ℓ),
      T.publicPacketValue K C cont observed keys.2 (S.enc κ keys.1 q (List.ofFn e))

theorem publicCpaProver_accept (S : QFHEScheme) (κ L ℓ : ℕ) (q : Bool → Str)
    (hLen : ∀ b, (q b).length = ℓ) (b : Bool)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ ℓ)),
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 (q b) (List.ofFn e)).length ≤ C) :
    cpaAccept S κ L (T.publicCpaProver K C cont observed (true :: q false ++ q true)) b =
      T.publicEncryptedPacketValue K C cont observed S κ L ℓ (q b) := by
  let reply := true :: q false ++ q true
  let s := T.initialRound K C reply
  let t := T.publicDecisionRound K C cont observed reply
  change cpaAccept S κ L ⟨T.proverSize K C reply, [s,t]⟩ b = _
  rw [cpaAccept_eq_chosenQuestionAccept S κ L ℓ s t (fun _ => q) (T.initialRound_sends K C q) (fun _ => hLen)]
  unfold chosenQuestionAccept publicEncryptedPacketValue
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  let keys := S.gen κ L (List.ofFn g)
  let φ := runLayered s.circ (loadX s.inW (padEnc keys.2) (zeroState (T.proverSize K C reply)))
  let weight : ℝ := ((2 : ℝ) ^ S.encCoins κ ℓ)⁻¹
  let ct (e : Qubits (S.encCoins κ ℓ)) := S.enc κ keys.1 (q b) (List.ofFn e)
  change (∑ a : Qubits s.outW.length, weight * ∑ e, finalResponseOne t (ct e) (project s.outW a φ)) =
    weight * ∑ e, T.publicPacketValue K C cont observed keys.2 (ct e)
  simp only [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ =>
    T.publicCpaProver_packetValue K C cont observed reply keys.2 (ct e) (hCap g e).1 (hCap g e).2

/-- IND-CPA bounds a common native continuation which may depend on the
entire opaque public packet of the challenge. -/
theorem publicEncryptedPacketValue_hiding (S : QFHEScheme) (κ L ℓ : ℕ) (q : Bool → Str)
    (hLen : ∀ b, (q b).length = ℓ)
    (hCap : ∀ (b : Bool) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ ℓ)),
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 (q b) (List.ofFn e)).length ≤ C)
    (σ η : ℝ) (hSize : ((T.publicCpaProver K C cont observed (true :: q false ++ q true)).size : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    |T.publicEncryptedPacketValue K C cont observed S κ L ℓ (q false) -
      T.publicEncryptedPacketValue K C cont observed S κ L ℓ (q true)| ≤ η := by
  rw [← T.publicCpaProver_accept K C cont observed S κ L ℓ q hLen false (hCap false),
    ← T.publicCpaProver_accept K C cont observed S κ L ℓ q hLen true (hCap true)]
  exact hSecure _ (T.publicCpaProver_valid K C cont observed _) hSize

end QSampVerif.NativePacket.FixedPacketTest
