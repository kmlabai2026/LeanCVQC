import Theorems.Lem_QSampVerif_NativePacketBanks
import Theorems.Lem_QSampVerif_NativeFixedReport

set_option autoImplicit false

namespace QSampVerif.NativePacket

open QAlgorithms QAlgorithms.Complexity

/-- A fixed ciphertext experiment with preparation, the original two-field
first response, and a native effect to evaluate on its state. -/
structure FixedPacketTest (n : ℕ) where
  prepare : Layered n
  first : RoundStep n
  firstDistinct : first.inW.Nodup
  effect : Layered n
  answer : Fin n

namespace FixedPacketTest

variable {n : ℕ}

abbrev packetSize (T : FixedPacketTest n) (K C : ℕ) := width K C T.first.inW.length

abbrev dataSize (T : FixedPacketTest n) (K C : ℕ) := n + T.packetSize K C

abbrev proverSize (T : FixedPacketTest n) (K C : ℕ) (reply : Str) := T.dataSize K C + reply.length

private abbrev replyWire (T : FixedPacketTest n) (K C : ℕ) (reply : Str) :=
  packetWire (T.dataSize K C) reply.length

abbrev replyWires (T : FixedPacketTest n) (K C : ℕ) (reply : Str) := List.ofFn (T.replyWire K C reply)

private def outerData (T : FixedPacketTest n) (K C : ℕ) (reply : Str) := coreWire (T.dataSize K C) reply.length

private def registerInput (T : FixedPacketTest n) (K C : ℕ) (reply : Str)
    (w : List (Fin (T.packetSize K C))) : List (Fin (T.proverSize K C reply)) :=
  (w.map (packetWire n (T.packetSize K C))).map (T.outerData K C reply)

private def replyCircuit (T : FixedPacketTest n) (K C : ℕ) (reply : Str) : Layered (T.proverSize K C reply) :=
  Steane.embedCircuit (T.outerData K C reply) (Steane.embedCircuit (coreWire n (T.packetSize K C)) T.prepare) ++
    fixedReportCircuit (T.replyWires K C reply) reply

def initialRound (T : FixedPacketTest n) (K C : ℕ) (reply : Str) : RoundStep (T.proverSize K C reply) where
  inW := T.registerInput K C reply (keyWires K C T.first.inW.length)
  circ := singletonLayers (T.replyCircuit K C reply)
  outW := T.replyWires K C reply

private def effectCircuit (T : FixedPacketTest n) (K C : ℕ) : Layered (T.dataSize K C) :=
  response T.first T.firstDistinct K C ++ Steane.embedCircuit (coreWire n (T.packetSize K C)) T.effect

def decisionRound (T : FixedPacketTest n) (K C : ℕ) (reply : Str) : RoundStep (T.proverSize K C reply) where
  inW := T.registerInput K C reply (cipherWires K C T.first.inW.length)
  circ := singletonLayers (Steane.embedCircuit (T.outerData K C reply) (T.effectCircuit K C))
  outW := [T.outerData K C reply (coreWire n (T.packetSize K C) T.answer)]

def cpaProver (T : FixedPacketTest n) (K C : ℕ) (reply : Str) : Prover :=
  ⟨T.proverSize K C reply, [T.initialRound K C reply, T.decisionRound K C reply]⟩

theorem cpaProver_valid (T : FixedPacketTest n) (K C : ℕ) (reply : Str) : (T.cpaProver K C reply).Valid := by
  intro s hs
  change s ∈ [T.initialRound K C reply, T.decisionRound K C reply] at hs
  rcases List.mem_cons.mp hs with h | h
  · subst s
    exact ⟨((keyWires_nodup _ _ _).map (packetWire _ _).injective).map (T.outerData _ _ _).injective,
      List.nodup_ofFn_ofInjective (T.replyWire K C reply).injective, singletonLayers_layerOk _⟩
  · have he := List.mem_singleton.mp h
    subst s
    exact ⟨((cipherWires_nodup _ _ _).map (packetWire _ _).injective).map (T.outerData _ _ _).injective,
      List.nodup_singleton _, singletonLayers_layerOk _⟩

private theorem append_run {m : ℕ} (a b : Layered m) (φ : QState m) :
    runLayered (a ++ b) φ = runLayered b (runLayered a φ) := List.foldl_append

private def replyBits (reply : Str) : Qubits reply.length := fun i => reply.getD i.val false

private theorem replyBits_xmask (reply : Str) : xmask (List.finRange reply.length) reply = replyBits reply := by
  rw [← List.ofFn_id, show (id : Fin reply.length → Fin reply.length) = Function.Embedding.refl _ from rfl,
    BoundedStackExecution.Padded.xmask_ofFn]
  funext i
  exact Steane.replaceBits_inside _ _ _ i

theorem initialRound_run (T : FixedPacketTest n) (K C : ℕ) (reply ek : Str) :
    let s := T.initialRound K C reply
    runLayered s.circ (loadX s.inW (padEnc ek) (zeroState (T.proverSize K C reply))) =
      withPacket (withPacket (runLayered T.prepare (zeroState n)) (initial K C T.first.inW.length ek [])) (replyBits reply) := by
  dsimp only [initialRound, replyCircuit, registerInput, outerData]
  rw [singletonLayers_run, ← withPacket_zero (T.dataSize K C) reply.length, withPacket_load_core,
    ← withPacket_zero n (T.packetSize K C), withPacket_load, initial_key]
  simp only [Bool.false_xor]
  rw [append_run, withPacket_embed, withPacket_embed, fixedReportCircuit_run]
  rw [show T.replyWires K C reply = (List.finRange reply.length).map (packetWire (T.dataSize K C) reply.length) from by
    rw [← List.ofFn_id, List.map_ofFn]
    rfl, withPacket_load, replyBits_xmask]
  simp only [Bool.false_xor]

/-- The scaled Born measurement of the chosen native effect on one payload. -/
noncomputable def packetValue (T : FixedPacketTest n) (ek ct : Str) : ℝ :=
  let φ := runLayered T.effect (runLayered T.first.circ (loadX T.first.inW (padEnc (tup [ek, ct]))
    (runLayered T.prepare (zeroState n))))
  ∑ x : Qubits n, if x T.answer then ‖φ x‖ ^ 2 else 0

theorem decisionRound_run (T : FixedPacketTest n) (K C : ℕ) (reply ek ct : Str)
    (hK : ek.length ≤ K) (hC : ct.length ≤ C) :
    let φ := runLayered T.prepare (zeroState n)
    finalResponseOne (T.decisionRound K C reply) ct (withPacket (withPacket φ (initial K C T.first.inW.length ek []))
      (replyBits reply)) = T.packetValue ek ct := by
  dsimp only [decisionRound]
  rw [finalResponseOne_singleton]
  dsimp only [registerInput, outerData]
  rw [singletonLayers_run, withPacket_load_core, withPacket_load, initial_add_cipher, withPacket_embed]
  let p := T.packetSize K C
  let d := T.dataSize K C
  let φ := runLayered T.prepare (zeroState n)
  let initialBank := initial K C T.first.inW.length ek ct
  let j := coreWire n p T.answer
  let prepared := withPacket φ initialBank
  change (∑ x : Qubits (d + reply.length), if (x ∘ coreWire d reply.length) j then
    ‖withPacket (runLayered (T.effectCircuit K C) prepared) (replyBits reply) x‖ ^ 2 else 0) = _
  rw [withPacket_event _ _ (fun x : Qubits d => x j)]
  have hStart := response_run T.first T.firstDistinct φ ek ct hK hC initialBank (initial_input ek ct)
    (initial_records ek ct) (initial_clean ek ct) (initial_result ek ct)
  dsimp only at hStart
  dsimp only [effectCircuit, prepared]
  rw [append_run, hStart, withPacket_embed]
  exact withPacket_event _ _ (fun x : Qubits n => x T.answer)

private def reported (T : FixedPacketTest n) (K C : ℕ) (reply : Str) : Qubits (T.replyWires K C reply).length :=
  fun i => reply.getD i.val false

private theorem reported_ofFn (T : FixedPacketTest n) (K C : ℕ) (reply : Str) :
    List.ofFn (T.reported K C reply) = reply := by
  apply List.ext_getElem
  · simp only [List.length_ofFn]
  · intro i hi hj
    rw [List.getElem_ofFn]
    simp [reported, List.getD_eq_getElem?_getD, hj]

theorem initialRound_sends (T : FixedPacketTest n) (K C : ℕ) (question : Bool → Str) :
    SendsChosenQuestions (T.initialRound K C (true :: question false ++ question true)) (fun _ => question) := by
  classical
  intro ek a h
  let reply := true :: question false ++ question true
  let φ := withPacket (runLayered T.prepare (zeroState n)) (initial K C T.first.inW.length ek [])
  rw [T.initialRound_run K C reply ek] at h
  have hn : project (T.replyWires K C reply) a (withPacket φ (replyBits reply)) ≠ 0 := h
  have hp := project_fixedPacket (p := reply.length) φ reply a
  have ha : a = T.reported K C reply := by
    by_contra hne
    exact hn (hp.trans (if_neg hne))
  rw [ha]
  exact T.reported_ofFn K C reply

theorem cpaProver_packetValue (T : FixedPacketTest n) (K C : ℕ) (reply ek ct : Str)
    (hK : ek.length ≤ K) (hC : ct.length ≤ C) :
    let s := T.initialRound K C reply
    let t := T.decisionRound K C reply
    (∑ a : Qubits s.outW.length, finalResponseOne t ct
      (project s.outW a (runLayered s.circ (loadX s.inW (padEnc ek) (zeroState (T.proverSize K C reply)))))) =
      T.packetValue ek ct := by
  classical
  let φ := withPacket (runLayered T.prepare (zeroState n)) (initial K C T.first.inW.length ek [])
  let t := T.decisionRound K C reply
  dsimp only
  rw [T.initialRound_run K C reply ek]
  change (∑ a : Qubits (T.replyWires K C reply).length,
    finalResponseOne t ct (project (T.replyWires K C reply) a (withPacket φ (replyBits reply)))) = _
  rw [Finset.sum_eq_single (T.reported K C reply)]
  · have hp := project_fixedPacket (p := reply.length) φ reply (T.reported K C reply)
    rw [show project (T.replyWires K C reply) (T.reported K C reply) (withPacket φ (replyBits reply)) = _ from
      hp.trans (if_pos rfl)]
    exact T.decisionRound_run K C reply ek ct hK hC
  · intro a _ ha
    have hp := project_fixedPacket (p := reply.length) φ reply a
    rw [show project (T.replyWires K C reply) a (withPacket φ (replyBits reply)) = 0 from hp.trans (if_neg ha)]
    exact finalResponseOne_zero_input t ct
  · simp

theorem cpaProver_size_le (T : FixedPacketTest n) (K C : ℕ) (reply : Str) :
    (T.cpaProver K C reply).size ≤ 2 * T.proverSize K C reply + 2 * (K + C) + reply.length +
      numInstr T.prepare + numInstr T.effect + numInstr (response T.first T.firstDistinct K C) + 1 := by
  have hReport : numInstr (fixedReportCircuit (T.replyWires K C reply) reply) ≤ T.proverSize K C reply :=
    fixedReportCircuit_numInstr_le (T.replyWires K C reply) reply
  have hApp {m : ℕ} (u v : Layered m) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
  simp only [cpaProver, Prover.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    initialRound, decisionRound, registerInput, replyCircuit, effectCircuit,
    keyWires, cipherWires, List.length_map, List.length_ofFn, List.length_cons, List.length_nil,
    singletonLayers_numInstr, hApp, NativeRoutedLookup.embedCircuit_numInstr]
  omega

noncomputable def encryptedPacketValue (T : FixedPacketTest n) (S : QFHEScheme) (κ L ℓ : ℕ) (q : Str) : ℝ :=
  ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
    let keys := S.gen κ L (List.ofFn g)
    ((2 : ℝ) ^ S.encCoins κ ℓ)⁻¹ * ∑ e : Qubits (S.encCoins κ ℓ),
      T.packetValue keys.2 (S.enc κ keys.1 q (List.ofFn e))

theorem cpaProver_accept (T : FixedPacketTest n) (S : QFHEScheme) (κ L ℓ K C : ℕ) (q : Bool → Str)
    (hLen : ∀ b, (q b).length = ℓ) (b : Bool)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ ℓ)),
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 (q b) (List.ofFn e)).length ≤ C) :
    cpaAccept S κ L (T.cpaProver K C (true :: q false ++ q true)) b = T.encryptedPacketValue S κ L ℓ (q b) := by
  let reply := true :: q false ++ q true
  let s := T.initialRound K C reply
  let t := T.decisionRound K C reply
  change cpaAccept S κ L ⟨T.proverSize K C reply, [s, t]⟩ b = _
  rw [cpaAccept_eq_chosenQuestionAccept S κ L ℓ s t (fun _ => q) (T.initialRound_sends K C q) (fun _ => hLen)]
  unfold chosenQuestionAccept encryptedPacketValue
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  let keys := S.gen κ L (List.ofFn g)
  let φ := runLayered s.circ (loadX s.inW (padEnc keys.2) (zeroState (T.proverSize K C reply)))
  let k : ℝ := ((2 : ℝ) ^ S.encCoins κ ℓ)⁻¹
  let ct (e : Qubits (S.encCoins κ ℓ)) := S.enc κ keys.1 (q b) (List.ofFn e)
  change (∑ a : Qubits s.outW.length, k * ∑ e, finalResponseOne t (ct e) (project s.outW a φ)) =
    k * ∑ e, T.packetValue keys.2 (ct e)
  simp only [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => T.cpaProver_packetValue K C reply keys.2 (ct e) (hCap g e).1 (hCap g e).2

/-- The observable calculated by any fixed native continuation inherits the
IND-CPA guarantee against its explicit two-round adversary. -/
theorem encryptedPacketValue_hiding (T : FixedPacketTest n) (S : QFHEScheme) (κ L ℓ K C : ℕ) (q : Bool → Str)
    (hLen : ∀ b, (q b).length = ℓ)
    (hCap : ∀ (b : Bool) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ ℓ)),
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 (q b) (List.ofFn e)).length ≤ C)
    (σ η : ℝ) (hSize : ((T.cpaProver K C (true :: q false ++ q true)).size : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    |T.encryptedPacketValue S κ L ℓ (q false) - T.encryptedPacketValue S κ L ℓ (q true)| ≤ η := by
  rw [← T.cpaProver_accept S κ L ℓ K C q hLen false (hCap false),
    ← T.cpaProver_accept S κ L ℓ K C q hLen true (hCap true)]
  exact hSecure _ (T.cpaProver_valid K C _) hSize

end FixedPacketTest

end QSampVerif.NativePacket
