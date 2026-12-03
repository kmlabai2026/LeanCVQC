import Theorems.Lem_QSampVerif_NativePublicReplyInstrument
import Theorems.Lem_QSampVerif_NativeMarkedExtraction

set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 1250000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript NativeFiniteChoice
open scoped Matrix Classical

/-- Reindex the ordered first report when its readout is embedded in a larger register. -/
def placedFirstReplyEquiv {n m : ℕ} (out : List (Fin n)) (core : Fin n ↪ Fin m) :
    Qubits out.length ≃ Qubits (out.map core).length :=
  Equiv.arrowCongr (finCongr (List.length_map (as := out) core).symm) (Equiv.refl Bool)

/-- Measuring the embedded report preserves initialized spectator coordinates. -/
theorem project_placedFirstReply {n m : ℕ} (out : List (Fin n)) (core : Fin n ↪ Fin m)
    (r : Qubits out.length) (ψ : QState n) :
    project (out.map core) (placedFirstReplyEquiv out core r) (Steane.onRegister core ψ) =
      Steane.onRegister core (project out r ψ) := by
  funext x
  have hBits : (∀ j : Fin (out.map core).length, x ((out.map core).get j) = placedFirstReplyEquiv out core r j) ↔
      ∀ j : Fin out.length, (x ∘ core) (out.get j) = r j := by
    let f := finCongr (List.length_map (as := out) core)
    have hg j : (out.map core).get j = core (out.get (f j)) := by
      simp [f,List.get_eq_getElem,finCongr,Fin.cast]
    have hr j : placedFirstReplyEquiv out core r j = r (f j) := rfl
    simp only [hg,hr]
    constructor
    · intro h j
      simpa only [Function.comp_apply,f.apply_symm_apply] using h (f.symm j)
    · intro h j
      exact h (f j)
  unfold project Steane.onRegister
  by_cases hx : Steane.outsideZero core x <;> simp only [hBits,hx,if_true,if_false,ite_self]

abbrev nativePublicRetainedBase {n : ℕ} (first : RoundStep n) (prep : Layered n) :=
  nativePublicSourceBase first prep (regularTagInputWire n) (retainedFlagWire n)

/-- Extract the physical chart while leaving the original public
challenge envelope and first raw response in separate registers. The
rest of the test can read both as classical controls. -/
def publicSourceChartBody {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ)
    (chart : Layered (regularTagWidth n))
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C)) :
    Layered ((nativePublicRetainedBase first prep).dataSize K C) :=
  let m := regularTagWidth n
  let r := (first.outW.map (regularTagInputWire n)).length
  let p := (nativePublicRetainedBase first prep).packetSize K C
  let tail : Layered (m+r+p) := body
  Steane.embedCircuit (coreWire (m+r) p) (Steane.embedCircuit (coreWire m r) chart) ++ tail

/-- The standard extracted chart before any forced twirl or suffix. -/
def retainedPublicExtractionBody {n : ℕ} (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (K C : ℕ)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C)) :
    Layered ((nativePublicRetainedBase first prep).dataSize K C) :=
  publicSourceChartBody first prep K C (nativeMarkedExtraction B anchor) body

/-- After the actual original first response, the public/private
division of the packet is unchanged by extraction. The raw reply
fiber is exactly the signed retained-source dilation on the original
projected response. -/
theorem nativePublicRetainedResponse_value {n : ℕ} (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (K C : ℕ)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (readout : Fin ((nativePublicRetainedBase first prep).dataSize K C)) (ek ct : Str) :
    let T := nativePublicRetainedBase first prep
    let msg := padEnc (tup [ek,ct])
    let bank := Steane.replaceBits (outputWire K C T.first.inW.length) (initial K C T.first.inW.length ek ct)
      (fun j => msg.getD j.val false)
    let φ := runLayered first.circ (loadX first.inW msg (runLayered prep (zeroState n)))
    nativePublicSourceBranchValue first prep (regularTagInputWire n) (retainedFlagWire n) K C
        (retainedPublicExtractionBody first B prep anchor K C body) readout ek ct =
      ∑ raw : Qubits first.outW.length, ∑ x, if x readout then
        ‖runLayered body (withPacket (withPacket
          (retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ project first.outW raw φ))
          (placedFirstReplyEquiv first.outW (regularTagInputWire n) raw)) bank) x‖^2 else 0 := by
  intro T msg bank φ
  let core := regularTagInputWire n
  let out := first.outW.map core
  let tape := T.packetSize K C
  let m := regularTagWidth n
  let area := m + out.length + tape
  let chart := nativeMarkedExtraction B anchor
  let e := placedFirstReplyEquiv first.outW core
  let step := retainedPublicExtractionBody first B prep anchor K C body
  let result (a : Qubits out.length) :=
    ∑ x : Qubits area, if x readout then ‖runLayered step (withPacket
      (withPacket (project out a (Steane.onRegister core φ)) a) bank) x‖^2 else 0
  change (∑ a, result a) = _
  rw [← e.sum_comp result]
  apply Finset.sum_congr rfl
  intro a _
  let state := project first.outW a φ
  unfold result
  rw [show project out (e a) (Steane.onRegister core φ) = Steane.onRegister core state from
    project_placedFirstReply first.outW core a φ]
  change (∑ x : Qubits area, if x readout then ‖runLayered
    (Steane.embedCircuit (coreWire (m+out.length) tape) (Steane.embedCircuit (coreWire m out.length) chart) ++
      (show Layered area from body))
    (withPacket (withPacket (Steane.onRegister core state) (e a)) bank) x‖^2 else 0) = _
  have hAppend (d e : Layered area) (ψ : QState area) : runLayered (d ++ e) ψ = runLayered e (runLayered d ψ) :=
    List.foldl_append ..
  rw [hAppend,withPacket_embed,withPacket_embed,nativeMarkedExtraction_apply]
  rfl

private theorem publicExtraction_target {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n)
    (l : List (Instr m)) (hl : l ∈ Steane.embedCircuit e c) (g : Instr m) (hg : g ∈ l)
    (u : Fin m) (hu : historyMixingWire g = some u) : u ∈ Set.range e := by
  rcases List.mem_map.mp hl with ⟨w,_,rfl⟩
  rcases List.mem_map.mp hg with ⟨a,_,rfl⟩
  cases a <;> simp only [Steane.embedInstr,historyMixingWire,Option.some.injEq] at hu <;>
    first | exact ⟨_,hu⟩ | cases hu

private theorem readoutAlt_ne_data (m r tape : ℕ) (a : Fin r) (j : Fin m) :
    coreWire (m+r) tape (packetWire m r a) ≠ coreWire (m+r) tape (coreWire m r j) := by
  intro h
  have he := congrArg Fin.val ((coreWire (m+r) tape).injective h)
  change m+a.val = j.val at he
  have hJ := j.isLt
  omega

/-- Using the retained chart does not alter the copied first reply,
even when the original prover measures repeated report wires. -/
theorem publicSourceChartBody_protected {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ)
    (chart : Layered (regularTagWidth n)) (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (hBody : ∀ l ∈ body, ∀ g ∈ l, ∀ u, historyMixingWire g = some u →
      ∀ r : Fin (first.outW.map (regularTagInputWire n)).length,
        coreWire (regularTagWidth n + (first.outW.map (regularTagInputWire n)).length)
          ((nativePublicRetainedBase first prep).packetSize K C)
          (packetWire (regularTagWidth n) (first.outW.map (regularTagInputWire n)).length r) ≠ u) :
    ∀ l ∈ publicSourceChartBody first prep K C chart body,
      ∀ g ∈ l, ∀ u, historyMixingWire g = some u →
        ∀ r : Fin (first.outW.map (regularTagInputWire n)).length,
          coreWire (regularTagWidth n + (first.outW.map (regularTagInputWire n)).length)
            ((nativePublicRetainedBase first prep).packetSize K C)
            (packetWire (regularTagWidth n) (first.outW.map (regularTagInputWire n)).length r) ≠ u := by
  intro l hl g hg u hu a
  let m := regularTagWidth n
  let r := (first.outW.map (regularTagInputWire n)).length
  let p := (nativePublicRetainedBase first prep).packetSize K C
  let e := coreWire (m+r) p
  let c := Steane.embedCircuit (coreWire m r) chart
  have hParts : l ∈ Steane.embedCircuit e c ∨ l ∈ body := List.mem_append.mp hl
  rcases hParts with hExtract | hRest
  · rcases List.mem_map.mp hExtract with ⟨word,hWord,rfl⟩
    rcases List.mem_map.mp hg with ⟨t,hT,rfl⟩
    have hEmbedded : historyMixingWire (Steane.embedInstr e t) = (historyMixingWire t).map e := by cases t <;> rfl
    have hMapped : (historyMixingWire t).map e = some u := hEmbedded.symm.trans hu
    cases he : historyMixingWire t with
    | none => rw [he] at hMapped; cases hMapped
    | some j =>
      have hu' : e j = u := Option.some.inj
        ((congrArg (Option.map (e : Fin (m+r) → Fin (m+r+p))) he).symm.trans hMapped)
      obtain ⟨k,hk⟩ := publicExtraction_target (coreWire m r) chart word hWord t hT j he
      intro hBad
      exact readoutAlt_ne_data m r p a k (hBad.trans (hu'.symm.trans (congrArg e hk.symm)))
  · exact hBody l hRest g hg u hu a

end QSampVerif.HNTest.NativeLabel
