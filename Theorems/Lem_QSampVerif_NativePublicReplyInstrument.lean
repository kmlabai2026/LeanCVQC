import Theorems.Lem_QSampVerif_NativePacketPublicContinuation
import Theorems.Lem_QSampVerif_NativeProtectedHistory
import Theorems.Lem_QSampVerif_HNDephasingPacket

set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical

/-- Record the first response while retaining the entire opaque
challenge bank and giving the continuation access to the copied reply. -/
def publicReplyContinuation {m tape : ℕ} (out : List (Fin m))
    (body : Layered (m + out.length + tape)) : Layered (m + out.length + tape) :=
  Steane.embedCircuit (coreWire (m + out.length) tape) (copyReport (Function.Embedding.refl _) out) ++ body

/-- Read the original raw response from the protected copy bank,
independently of the current state of the original measured wires. -/
def publicReplyRead {m tape : ℕ} (out : List (Fin m))
    (x : Qubits (m + out.length + tape)) : Qubits out.length :=
  x ∘ coreWire (m + out.length) tape ∘ packetWire m out.length

private theorem copyFirstReply_sum {m : ℕ} (out : List (Fin m)) (ψ : QState m) :
    runLayered (copyReport (Function.Embedding.refl _) out) (withPacket ψ (fun _ => false)) =
      ∑ raw : Qubits out.length, withPacket (project out raw ψ) raw := by
  funext x
  rw [copyReport_withPacket,Finset.sum_apply]
  let a := x ∘ packetWire m out.length
  let data := x ∘ coreWire m out.length
  change (if ∀ j : Fin out.length, data (out.get j) = a j then ψ data else 0) =
    ∑ raw, if a = raw then project out raw ψ data else 0
  rw [Finset.sum_eq_single a]
  · simp [project]
  · intro r _ hr
    exact if_neg hr.symm
  · simp

/-- The copied raw reply is classical for a continuation that uses it
as a protected input. Its acceptance is the sum of the original
subnormalized first-response branches. All public challenge bits
remain available in each branch. -/
theorem publicReplyContinuation_event {m tape : ℕ} (out : List (Fin m)) (ψ : QState m)
    (payload : Qubits tape) (body : Layered (m + out.length + tape))
    (event : Qubits (m + out.length + tape) → Bool)
    (hRead : ∀ r x, runLayered body (withPacket (withPacket (project out r ψ) r) payload) x ≠ 0 →
      publicReplyRead (tape := tape) out x = r) :
    let input := withPacket (withPacket ψ (fun _ => false)) payload
    let branch (r : Qubits out.length) := runLayered body (withPacket (withPacket (project out r ψ) r) payload)
    (∑ x, if event x then ‖runLayered (publicReplyContinuation out body) input x‖^2 else 0) =
      ∑ r : Qubits out.length, ∑ x, if event x then ‖branch r x‖^2 else 0 := by
  intro input branch
  let before := runLayered (copyReport (Function.Embedding.refl _) out) (withPacket ψ (fun _ => false))
  let after := runLayered body (withPacket before payload)
  have hAfter : runLayered (publicReplyContinuation out body) input = after := by
    dsimp only [publicReplyContinuation,input,after,before]
    rw [show ∀ (a b : Layered (m + out.length + tape)) φ,
      runLayered (a ++ b) φ = runLayered b (runLayered a φ) from fun _ _ _ => List.foldl_append ..,
      withPacket_embed]
  have hPackets : withPacket before payload = ∑ r, withPacket (withPacket (project out r ψ) r) payload := by
    unfold before
    rw [copyFirstReply_sum]
    funext x
    simp only [withPacket,Finset.sum_apply]
    split <;> simp_all
  have hSum : after = ∑ r, branch r := by
    unfold after
    rw [hPackets,← nativeCircuitLinear_apply,map_sum]
    simp only [nativeCircuitLinear_apply,branch]
  have hZero (r : Qubits out.length) (x : Qubits (m + out.length + tape))
      (hr : r ≠ publicReplyRead (tape := tape) out x) : branch r x = 0 := by
    by_contra h
    exact hr (hRead r x h).symm
  have hOne (x : Qubits (m + out.length + tape)) : ‖after x‖^2 = ∑ r, ‖branch r x‖^2 := by
    rw [hSum,Finset.sum_apply,Finset.sum_eq_single (publicReplyRead (tape := tape) out x),
      Finset.sum_eq_single (publicReplyRead (tape := tape) out x)]
    · intro r _ hr
      rw [hZero r x hr,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    · simp
    · intro r _ hr
      exact hZero r x hr
    · simp
  rw [hAfter]
  simp only [hOne,Finset.ite_sum_zero]
  exact Finset.sum_comm

/-- The original first response is placed on the live prover core.
Fresh native extraction and reply slots remain in its ambient chart. -/
abbrev nativePublicSourceBase {n m : ℕ} (first : RoundStep n) (prep : Layered n)
    (core : Fin n ↪ Fin m) (sink : Fin m) :=
  nativeEventPacketTest first prep core [] sink

/-- The per-key/ciphertext source test with exact first-reply projection
on the original measured wires. The packet bank remains an input to
the supplied extraction and continuation circuit. -/
noncomputable def nativePublicSourceBranchValue {n m : ℕ} (first : RoundStep n) (prep : Layered n)
    (core : Fin n ↪ Fin m) (sink : Fin m) (K C : ℕ)
    (body : Layered ((nativePublicSourceBase first prep core sink).dataSize K C))
    (readout : Fin ((nativePublicSourceBase first prep core sink).dataSize K C)) (ek ct : Str) : ℝ :=
  let T := nativePublicSourceBase first prep core sink
  let out := first.outW.map core
  let msg := padEnc (tup [ek,ct])
  let bank := Steane.replaceBits (outputWire K C T.first.inW.length) (initial K C T.first.inW.length ek ct)
    (fun j => msg.getD j.val false)
  let φ := runLayered first.circ (loadX first.inW msg (runLayered prep (zeroState n)))
  ∑ raw : Qubits out.length, ∑ x, if x readout then
    ‖runLayered body (withPacket (withPacket (project out raw (Steane.onRegister core φ)) raw) bank) x‖^2 else 0

/-- The exact input to the selected encrypted continuation on one raw
reply, with the supplied public packet and the original copied report
both available in their actual registers. -/
noncomputable def nativePublicSourceReplyInput {n m : ℕ} (first : RoundStep n) (prep : Layered n)
    (core : Fin n ↪ Fin m) (sink : Fin m) (K C : ℕ) (ek ct : Str)
    (raw : Qubits (first.outW.map core).length) :
    QState ((nativePublicSourceBase first prep core sink).dataSize K C) :=
  let T := nativePublicSourceBase first prep core sink
  let out := first.outW.map core
  let msg := padEnc (tup [ek,ct])
  let bank := Steane.replaceBits (outputWire K C T.first.inW.length) (initial K C T.first.inW.length ek ct)
    (fun j => msg.getD j.val false)
  let φ := runLayered first.circ (loadX first.inW msg (runLayered prep (zeroState n)))
  withPacket (withPacket (project out raw (Steane.onRegister core φ)) raw) bank

/-- An exact preserved raw record suffices for the comparison.
The native circuit may reversibly touch a raw bit during its work
provided each output fiber has its actual original raw report. -/
theorem nativePublicSourceBase_replyValue_of_support {n m : ℕ} (first : RoundStep n) (prep : Layered n)
    (core : Fin n ↪ Fin m) (sink : Fin m) (K C : ℕ)
    (body : Layered ((nativePublicSourceBase first prep core sink).dataSize K C))
    (readout : Fin ((nativePublicSourceBase first prep core sink).dataSize K C)) (ek ct : Str)
    (hSupport : ∀ raw x,
      runLayered body (nativePublicSourceReplyInput first prep core sink K C ek ct raw) x ≠ 0 →
        publicReplyRead (tape := (nativePublicSourceBase first prep core sink).packetSize K C)
          (first.outW.map core) x = raw) :
    let T := nativePublicSourceBase first prep core sink
    T.publicPacketValue K C (publicReplyContinuation (first.outW.map core) body) readout ek ct =
      nativePublicSourceBranchValue first prep core sink K C body readout ek ct := by
  intro T
  let out := first.outW.map core
  let p := T.packetSize K C
  let msg := padEnc (tup [ek,ct])
  let bank := Steane.replaceBits (outputWire K C T.first.inW.length) (initial K C T.first.inW.length ek ct)
    (fun j => msg.getD j.val false)
  let φ := runLayered first.circ (loadX first.inW msg (runLayered prep (zeroState n)))
  let start := Steane.onRegister core (runLayered prep (zeroState n))
  let ψ := Steane.onRegister core φ
  have hPrep : runLayered T.prepare (zeroState (m + out.length)) = withPacket start (fun _ : Fin out.length => false) := by
    change runLayered (Steane.embedCircuit (coreWire m out.length) (Steane.embedCircuit core prep)) (zeroState _) = _
    rw [← withPacket_zero m out.length,withPacket_embed,← Steane.onRegister_zero core,Steane.run_onRegister]
  have hResponse : runLayered T.first.circ (loadX T.first.inW msg (withPacket start (fun _ : Fin out.length => false))) =
      withPacket ψ (fun _ : Fin out.length => false) := by
    change runLayered (Steane.embedCircuit (coreWire m out.length) (Steane.embedCircuit core first.circ))
      (loadX ((first.inW.map core).map (coreWire m out.length)) msg
        (withPacket (Steane.onRegister core (runLayered prep (zeroState n))) (fun _ => false))) = _
    rw [withPacket_load_core,withPacket_embed,Steane.onRegister_loadX,Steane.run_onRegister]
  let stage (raw : Qubits out.length) := withPacket (withPacket (project out raw ψ) raw) bank
  have hOut (raw : Qubits out.length) (x : Qubits (m + out.length + p))
      (hx : runLayered body (stage raw) x ≠ 0) : publicReplyRead (tape := p) out x = raw :=
    hSupport raw x hx
  let run (v : QState (m + out.length)) := runLayered T.first.circ (loadX T.first.inW msg v)
  let accept (v : QState (m + out.length)) :=
    ∑ x, if x readout then ‖runLayered (publicReplyContinuation out body) (withPacket v bank) x‖^2 else 0
  have hRun : run (runLayered T.prepare (zeroState (m + out.length))) = withPacket ψ (fun _ => false) :=
    (congrArg run hPrep).trans hResponse
  change accept (run (runLayered T.prepare (zeroState (m + out.length)))) = _
  exact (congrArg accept hRun).trans (publicReplyContinuation_event out ψ bank body (fun x => x readout) hOut)

/-- Certify the exact native source detector that keeps the opaque
challenge packet and every original raw reply. Its continuation may
branch on that reply and on the packet. -/
theorem nativePublicSourceBase_replyValue {n m : ℕ} (first : RoundStep n) (prep : Layered n)
    (core : Fin n ↪ Fin m) (sink : Fin m) (K C : ℕ)
    (body : Layered ((nativePublicSourceBase first prep core sink).dataSize K C))
    (readout : Fin ((nativePublicSourceBase first prep core sink).dataSize K C)) (ek ct : Str)
    (hProtected : ∀ l ∈ body, ∀ g ∈ l, ∀ u, historyMixingWire g = some u →
      ∀ r : Fin (first.outW.map core).length,
        coreWire (m + (first.outW.map core).length)
          ((nativePublicSourceBase first prep core sink).packetSize K C)
          (packetWire m (first.outW.map core).length r) ≠ u) :
    let T := nativePublicSourceBase first prep core sink
    T.publicPacketValue K C (publicReplyContinuation (first.outW.map core) body) readout ek ct =
      nativePublicSourceBranchValue first prep core sink K C body readout ek ct := by
  intro T
  let out := first.outW.map core
  let p := T.packetSize K C
  let msg := padEnc (tup [ek,ct])
  let bank := Steane.replaceBits (outputWire K C T.first.inW.length) (initial K C T.first.inW.length ek ct)
    (fun j => msg.getD j.val false)
  let φ := runLayered first.circ (loadX first.inW msg (runLayered prep (zeroState n)))
  let ψ := Steane.onRegister core φ
  let stage (raw : Qubits out.length) := withPacket (withPacket (project out raw ψ) raw) bank
  let report (x : Qubits (m + out.length + p)) := publicReplyRead (tape := p) out x
  have hStage (raw : Qubits out.length) : markedHistoryFiber report raw (stage raw) = stage raw := by
    funext x
    by_cases hx : report x = raw
    · simp only [markedHistoryFiber,if_pos hx]
    · have hx0 : stage raw x = 0 := by
        unfold stage withPacket
        change (if (x ∘ packetWire (m + out.length) p) = bank then
          if (x ∘ coreWire (m + out.length) p ∘ packetWire m out.length) = raw then
            project out raw ψ (x ∘ coreWire (m + out.length) p ∘ coreWire m out.length) else 0 else 0) = _
        simp only [show ¬ (x ∘ coreWire (m + out.length) p ∘ packetWire m out.length) = raw from hx,if_false,ite_self]
      simp only [markedHistoryFiber,if_neg hx,hx0]
  have hRead (l : List (Instr (m + out.length + p))) (hl : l ∈ body)
      (g : Instr (m + out.length + p)) (hg : g ∈ l) (u : Fin (m + out.length + p))
      (hu : historyMixingWire g = some u) (x : Qubits (m + out.length + p)) (b : Bool) :
      report (Function.update x u b) = report x := by
    funext r
    exact Function.update_of_ne (hProtected l hl g hg u hu r) _ _
  have hOut (raw : Qubits out.length) (x : Qubits (m + out.length + p))
      (hx : runLayered body (stage raw) x ≠ 0) : report x = raw := by
    have h := runLayered_historyFiber report raw body hRead (stage raw)
    rw [hStage] at h
    by_cases hSame : report x = raw
    · exact hSame
    · have hVal := congrFun h x
      rw [markedHistoryFiber,if_neg hSame] at hVal
      exact (hx hVal.symm).elim
  exact nativePublicSourceBase_replyValue_of_support first prep core sink K C body readout ek ct hOut

private theorem nativePublicSourceBranchValue_eq_indcpa_of_value {n m : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first : RoundStep n) (prep : Layered n) (core : Fin n ↪ Fin m) (sink : Fin m)
    (body : Layered ((nativePublicSourceBase first prep core sink).dataSize K C))
    (readout : Fin ((nativePublicSourceBase first prep core sink).dataSize K C))
    (q : Bool → Question 9) (hQ : ∀ b, (q b).jointSize ≤ 3)
    (hCap : ∀ (b : Bool) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))),
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 ((q b).fixedCode (Question.frameWidth 9)) (List.ofFn e)).length ≤ C)
    (hMatch : ∀ (ek ct : Str),
      (nativePublicSourceBase first prep core sink).publicPacketValue K C
        (publicReplyContinuation (first.outW.map core) body) readout ek ct =
        nativePublicSourceBranchValue first prep core sink K C body readout ek ct) :
    let ℓ := Question.frameWidth 9
    let value (b : Bool) :=
      ((2 : ℝ)^S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
        let keys := S.gen κ L (List.ofFn g)
        ((2 : ℝ)^S.encCoins κ ℓ)⁻¹ * ∑ e : Qubits (S.encCoins κ ℓ),
          nativePublicSourceBranchValue first prep core sink K C body readout keys.2
            (S.enc κ keys.1 ((q b).fixedCode ℓ) (List.ofFn e))
    |value false - value true| =
      indcpaAdvantage S κ L ((nativePublicSourceBase first prep core sink).publicCpaProver K C
        (publicReplyContinuation (first.outW.map core) body) readout
        (true :: (q false).fixedCode (Question.frameWidth 9) ++ (q true).fixedCode (Question.frameWidth 9))) := by
  intro ℓ value
  let T := nativePublicSourceBase first prep core sink
  let c := publicReplyContinuation (first.outW.map core) body
  let question (b : Bool) := (q b).fixedCode ℓ
  have hLen (b : Bool) : (question b).length = ℓ := sourceQuestion_frame_length (q b) (hQ b)
  have hValue (b : Bool) : T.publicEncryptedPacketValue K C c readout S κ L ℓ (question b) = value b := by
    unfold FixedPacketTest.publicEncryptedPacketValue
    simp only [c,T,question,value,hMatch]
  rw [← hValue false,← hValue true]
  rw [← T.publicCpaProver_accept K C c readout S κ L ℓ question hLen false (hCap false),
    ← T.publicCpaProver_accept K C c readout S κ L ℓ question hLen true (hCap true)]
  rfl

/-- The two actual physical challenge experiments give exactly the
IND-CPA advantage of their common native continuation. -/
theorem nativePublicSourceBranchValue_eq_indcpa {n m : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first : RoundStep n) (prep : Layered n) (core : Fin n ↪ Fin m) (sink : Fin m)
    (body : Layered ((nativePublicSourceBase first prep core sink).dataSize K C))
    (readout : Fin ((nativePublicSourceBase first prep core sink).dataSize K C))
    (q : Bool → Question 9) (hQ : ∀ b, (q b).jointSize ≤ 3)
    (hCap : ∀ (b : Bool) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))),
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 ((q b).fixedCode (Question.frameWidth 9)) (List.ofFn e)).length ≤ C)
    (hProtected : ∀ l ∈ body, ∀ g ∈ l, ∀ u, historyMixingWire g = some u →
      ∀ r : Fin (first.outW.map core).length,
        coreWire (m + (first.outW.map core).length)
          ((nativePublicSourceBase first prep core sink).packetSize K C)
          (packetWire m (first.outW.map core).length r) ≠ u) :
    let ℓ := Question.frameWidth 9
    let value (b : Bool) :=
      ((2 : ℝ)^S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
        let keys := S.gen κ L (List.ofFn g)
        ((2 : ℝ)^S.encCoins κ ℓ)⁻¹ * ∑ e : Qubits (S.encCoins κ ℓ),
          nativePublicSourceBranchValue first prep core sink K C body readout keys.2
            (S.enc κ keys.1 ((q b).fixedCode ℓ) (List.ofFn e))
    |value false - value true| =
      indcpaAdvantage S κ L ((nativePublicSourceBase first prep core sink).publicCpaProver K C
        (publicReplyContinuation (first.outW.map core) body) readout
        (true :: (q false).fixedCode (Question.frameWidth 9) ++ (q true).fixedCode (Question.frameWidth 9))) := by
  exact nativePublicSourceBranchValue_eq_indcpa_of_value S κ L K C first prep core sink body readout q hQ hCap
    (fun ek ct => nativePublicSourceBase_replyValue first prep core sink K C body readout ek ct hProtected)

/-- Exact original record support gives the same IND-CPA experiment
without requiring pointwise gate restrictions on reversible work. -/
theorem nativePublicSourceBranchValue_eq_indcpa_of_support {n m : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first : RoundStep n) (prep : Layered n) (core : Fin n ↪ Fin m) (sink : Fin m)
    (body : Layered ((nativePublicSourceBase first prep core sink).dataSize K C))
    (readout : Fin ((nativePublicSourceBase first prep core sink).dataSize K C))
    (q : Bool → Question 9) (hQ : ∀ b, (q b).jointSize ≤ 3)
    (hCap : ∀ (b : Bool) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))),
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 ((q b).fixedCode (Question.frameWidth 9)) (List.ofFn e)).length ≤ C)
    (hSupport : ∀ (ek ct : Str) raw x,
      runLayered body (nativePublicSourceReplyInput first prep core sink K C ek ct raw) x ≠ 0 →
        publicReplyRead (tape := (nativePublicSourceBase first prep core sink).packetSize K C)
          (first.outW.map core) x = raw) :
    let ℓ := Question.frameWidth 9
    let value (b : Bool) :=
      ((2 : ℝ)^S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
        let keys := S.gen κ L (List.ofFn g)
        ((2 : ℝ)^S.encCoins κ ℓ)⁻¹ * ∑ e : Qubits (S.encCoins κ ℓ),
          nativePublicSourceBranchValue first prep core sink K C body readout keys.2
            (S.enc κ keys.1 ((q b).fixedCode ℓ) (List.ofFn e))
    |value false - value true| =
      indcpaAdvantage S κ L ((nativePublicSourceBase first prep core sink).publicCpaProver K C
        (publicReplyContinuation (first.outW.map core) body) readout
        (true :: (q false).fixedCode (Question.frameWidth 9) ++ (q true).fixedCode (Question.frameWidth 9))) := by
  exact nativePublicSourceBranchValue_eq_indcpa_of_value S κ L K C first prep core sink body readout q hQ hCap
    (fun ek ct => nativePublicSourceBase_replyValue_of_support first prep core sink K C body readout ek ct (hSupport ek ct))

/-- The IND-CPA bound applies to the actual outcome-forgotten
first-response sum, with the original opaque challenge and raw reply
available to one common admissible continuation. -/
theorem nativePublicSourceBranchValue_hiding {n m : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first : RoundStep n) (prep : Layered n) (core : Fin n ↪ Fin m) (sink : Fin m)
    (body : Layered ((nativePublicSourceBase first prep core sink).dataSize K C))
    (readout : Fin ((nativePublicSourceBase first prep core sink).dataSize K C))
    (q : Bool → Question 9) (hQ : ∀ b, (q b).jointSize ≤ 3) (σ η : ℝ)
    (hCap : ∀ (b : Bool) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))),
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 ((q b).fixedCode (Question.frameWidth 9)) (List.ofFn e)).length ≤ C)
    (hSize : ((nativePublicSourceBase first prep core sink).publicCpaProver K C
      (publicReplyContinuation (first.outW.map core) body) readout
      (true :: (q false).fixedCode (Question.frameWidth 9) ++ (q true).fixedCode (Question.frameWidth 9))).size ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η)
    (hProtected : ∀ l ∈ body, ∀ g ∈ l, ∀ u, historyMixingWire g = some u →
      ∀ r : Fin (first.outW.map core).length,
        coreWire (m + (first.outW.map core).length)
          ((nativePublicSourceBase first prep core sink).packetSize K C)
          (packetWire m (first.outW.map core).length r) ≠ u) :
    let ℓ := Question.frameWidth 9
    let value (b : Bool) :=
      ((2 : ℝ)^S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
        let keys := S.gen κ L (List.ofFn g)
        ((2 : ℝ)^S.encCoins κ ℓ)⁻¹ * ∑ e : Qubits (S.encCoins κ ℓ),
          nativePublicSourceBranchValue first prep core sink K C body readout keys.2
            (S.enc κ keys.1 ((q b).fixedCode ℓ) (List.ofFn e))
    |value false - value true| ≤ η := by
  have h := nativePublicSourceBranchValue_eq_indcpa S κ L K C first prep core sink body readout q hQ hCap hProtected
  exact h.trans_le (hSecure _ ((nativePublicSourceBase first prep core sink).publicCpaProver_valid K C _ _ _) hSize)

end QSampVerif.HNTest
