import Theorems.Lem_QSampVerif_NativeSourceTapeSubexponential
import Theorems.Lem_QSampVerif_NativeSourceGrowingTapeCut

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 8400

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical

/-- The selected continuation lives in the common enlarged chart.
Both the original copied raw report and the opaque CPA packet are
kept on separate registers by the native challenge experiment. -/
def nativePlacedSourceBodyCore {n m : ℕ} (first : RoundStep n) (prep : Layered n)
    (core : Fin n ↪ Fin m) (sink : Fin m) (K C : ℕ) :
    Fin m ↪ Fin ((nativePublicSourceBase first prep core sink).dataSize K C) :=
  let out := (first.outW.map core).length
  let T := nativePublicSourceBase first prep core sink
  (coreWire m out).trans (coreWire (m+out) (T.packetSize K C))

theorem nativePlacedSourceBodyCore_raw_off {n m : ℕ} (first : RoundStep n) (prep : Layered n)
    (core : Fin n ↪ Fin m) (sink : Fin m) (K C : ℕ)
    (r : Fin (first.outW.map core).length) :
    coreWire (m+(first.outW.map core).length) ((nativePublicSourceBase first prep core sink).packetSize K C)
        (packetWire m (first.outW.map core).length r) ∉
      Set.range (nativePlacedSourceBodyCore first prep core sink K C) := by
  rintro ⟨i,h⟩
  have hVal := congrArg Fin.val h
  change i.val = m+r.val at hVal
  omega

/-- A protected physical suffix acts directly on the original placed
first-reply branch. The two extra challenge registers contribute no
weight factor when the readout lies in the continuation's chart. -/
theorem nativePlacedSourceBranchValue_eq_body {n m : ℕ} (first : RoundStep n) (prep : Layered n)
    (core : Fin n ↪ Fin m) (sink : Fin m) (K C : ℕ) (G : Layered m) (ek ct : Str) :
    let _T := nativePublicSourceBase first prep core sink
    let e := nativePlacedSourceBodyCore first prep core sink K C
    let msg := padEnc (tup [ek,ct])
    let ψ := Steane.onRegister core (runLayered first.circ (loadX first.inW msg (runLayered prep (zeroState n))))
    let out := first.outW.map core
    nativePublicSourceBranchValue first prep core sink K C (Steane.embedCircuit e G) (e sink) ek ct =
      ∑ raw : Qubits out.length, ∑ x : Qubits m, if x sink then ‖runLayered G (project out raw ψ) x‖^2 else 0 := by
  intro T e msg ψ out
  unfold nativePublicSourceBranchValue
  apply Finset.sum_congr rfl
  intro raw _
  let bank := Steane.replaceBits (outputWire K C T.first.inW.length) (initial K C T.first.inW.length ek ct)
    (fun j => msg.getD j.val false)
  let χ := project out raw ψ
  let inner := coreWire m out.length
  let outer := coreWire (m+out.length) (T.packetSize K C)
  have hPlaced : Steane.embedCircuit e G = Steane.embedCircuit outer (Steane.embedCircuit inner G) := by
    have hg (g : Instr m) : Steane.embedInstr e g = Steane.embedInstr outer (Steane.embedInstr inner g) := by
      cases g <;> rfl
    unfold Steane.embedCircuit
    simp only [List.map_map,Function.comp_def]
    exact congrArg (fun f => G.map (fun l => l.map f)) (funext hg)
  have hRun : runLayered (Steane.embedCircuit e G) (withPacket (withPacket χ raw) bank) =
      withPacket (withPacket (runLayered G χ) raw) bank := by
    rw [hPlaced]
    change runLayered (Steane.embedCircuit (coreWire (m+out.length) (T.packetSize K C))
      (Steane.embedCircuit (coreWire m out.length) G))
      (withPacket (n := m+out.length) (packet := T.packetSize K C) (withPacket χ raw) bank) = _
    rw [withPacket_embed,withPacket_embed]
  change (∑ x, if x (e sink) then
    ‖runLayered (Steane.embedCircuit e G) (withPacket (withPacket χ raw) bank) x‖^2 else 0) = _
  rw [hRun]
  change (∑ x : Qubits (m+out.length+T.packetSize K C), if (x ∘ coreWire (m+out.length) (T.packetSize K C))
      (coreWire m out.length sink) then
      ‖withPacket (withPacket (runLayered G χ) raw) bank x‖^2 else 0) = _
  exact (withPacket_event (withPacket (runLayered G χ) raw) bank (fun x => x (coreWire m out.length sink))).trans
    (withPacket_event (runLayered G χ) raw (fun x => x sink))

/-- The original placed source continuation gives a single ciphertext
comparison of polynomial size. Its own circuit never touches either
challenge-copy register, so all protected raw histories stay grouped in
the physical IND-CPA probability. -/
theorem nativePlacedSourceResidual_of_ambientCircuit_abs_le {n m : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first : RoundStep n) (prep : Layered n) (core : Fin n ↪ Fin m) (sink : Fin m)
    (G : PublicSourceResidualWord → Layered m)
    (axes : SourceAxisRequest) (reference : Question 9) (hRef : reference.jointSize ≤ 3) (σ η : ℝ)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (q : Str),
      q.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 q (List.ofFn e)).length ≤ C)
    (hSize : ∀ word, let T := nativePublicSourceBase first prep core sink
      (2*T.dataSize K C+2*(K+C)+3*(1+2*Question.frameWidth 9)+numInstr prep+
        numInstr (G word)+first.outW.length+numInstr (responseAny T.first K C)+1 : ℕ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    let e := nativePlacedSourceBodyCore first prep core sink K C
    |publicSourceResidualScore
      (nativePlacedSourceWordValue S κ L K C first prep core sink (fun w => Steane.embedCircuit e (G w)) (e sink))
        axes reference| ≤ 20*η := by
  intro e
  refine nativePlacedSourceResidual_abs_le S κ L K C first prep core sink (fun w => Steane.embedCircuit e (G w))
    (e sink) axes reference hRef σ η hCap ?_ hSecure ?_
  · intro w
    rw [NativeRoutedLookup.embedCircuit_numInstr]
    exact hSize w
  · intro word layer hLayer gate hGate cell hCell raw hEq
    have hMem := embeddedSuffix_mixing_mem e (G word) layer hLayer gate hGate cell hCell
    exact nativePlacedSourceBodyCore_raw_off first prep core sink K C raw (hEq ▸ hMem)

end QSampVerif.HNTest.NativeLabel
