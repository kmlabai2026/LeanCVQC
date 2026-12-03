import Theorems.Lem_QSampVerif_RSPNativeCounterTemplate
import Theorems.Lem_QSampVerif_NativePreparedFlag
import Theorems.Lem_QSampVerif_NativeRuntimeTranscript

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity Turing
open BoundedStackExecution E261Clock NativeTapeTemplate NativeFixedTranscript HonestSourceEval
open scoped Classical Matrix

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The literal pre-tag log's three verifier counters. -/
def rspCounterWord (kept tested won : ℕ) : Str := tup [unary kept, unary tested, unary won]

theorem rspCounterWord_eq_iff (k t w k' t' w' : ℕ) :
    rspCounterWord k t w = rspCounterWord k' t' w' ↔ k = k' ∧ t = t' ∧ w = w' := by
  constructor
  · intro h
    choose field _ hField using (fun i : Fin 3 => tupField_polytime i)
    let a : Fin 3 → Str := ![unary k, unary t, unary w]
    let b : Fin 3 → Str := ![unary k', unary t', unary w']
    have hTuple : tup (List.ofFn a) = tup (List.ofFn b) := h
    have hLen (i : Fin 3) : (a i).length = (b i).length := by
      have he := congrArg (field i) hTuple
      rw [hField i a, hField i b] at he
      exact congrArg List.length he
    refine ⟨?_, ?_, ?_⟩
    · simpa [a, b, unary] using hLen 0
    · simpa [a, b, unary] using hLen 1
    · simpa [a, b, unary] using hLen 2
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

private theorem paddedBank_eq_iff (cap : ℕ) (a b : Str) (ha : a.length ≤ cap) (hb : b.length ≤ cap) :
    paddedBank cap a = paddedBank cap b ↔ a = b := by
  constructor
  · intro h
    have he := congrArg unpadBank h
    simpa only [unpadBank_paddedBank, List.take_of_length_le ha, List.take_of_length_le hb] using he
  · rintro rfl
    rfl

variable {S : QFHEScheme} {f : Str → Str}
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

/-- A physical output bit computes membership in any fixed literal source
counter event, directly from the raw report wires and private tape. -/
theorem rspCounterFlag_probability {m width size : ℕ}
    (cap t clip C₀ d κ L bits n kept tested won : ℕ) (modes : List RSPComputationMode)
    (code input : Str) (tapeWire : Fin size ↪ Fin width) (reports : List (List (Fin width)))
    (P : ProgramLayout m width (Padded.width M.toTM2ComputableAux cap t))
    (F : NativeLiteralMatch.Layout m)
    (hPattern : F.pattern = List.ofFn fun i =>
      (P.work (Padded.outputWire M.toTM2ComputableAux cap t i), paddedBank cap (rspCounterWord kept tested won) i))
    (hZeroOff : F.zero ∉ Set.range P.work) (hFlagsOff : ∀ j, F.flags j ∉ Set.range P.work)
    (hTargetOff : F.target ∉ Set.range P.work)
    (hZeroSource : F.zero ∉ Set.range P.source) (hFlagsSource : ∀ j, F.flags j ∉ Set.range P.source)
    (hTargetSource : F.target ∉ Set.range P.source)
    (hTime : M.time.eval (rspCounterTemplate tapeWire reports clip C₀ d κ L bits n modes code input).length ≤ t)
    (hCap : (rspCounterTemplate tapeWire reports clip C₀ d κ L bits n modes code input).length +
      t * pushMax M.tm.m ≤ cap)
    (hWidth : ∀ a : Qubits width,
      (f (instantiate a (rspCounterTemplate tapeWire reports clip C₀ d κ L bits n modes code input))).length ≤ cap)
    (hGoalWidth : (rspCounterWord kept tested won).length ≤ cap)
    (hCounter : ∀ a : Qubits width,
      let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) (List.ofFn (a ∘ tapeWire))
        (reports.map fun row => (row.map a).take clip)
      f (instantiate a (rspCounterTemplate tapeWire reports clip C₀ d κ L bits n modes code input)) =
        rspCounterWord log.retained.length log.tests log.wins)
    (ψ : QState width) :
    let w := rspCounterTemplate tapeWire reports clip C₀ d κ L bits n modes code input
    let out := runLayered (programFlagCircuit M cap t P F w) (Steane.onRegister P.source ψ)
    (∑ x : Qubits m, if x F.target then ‖out x‖ ^ 2 else 0) =
      ∑ a : Qubits width,
        let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) (List.ofFn (a ∘ tapeWire))
          (reports.map fun row => (row.map a).take clip)
        if log.retained.length = kept ∧ log.tests = tested ∧ log.wins = won then ‖ψ a‖ ^ 2 else 0 := by
  let w := rspCounterTemplate tapeWire reports clip C₀ d κ L bits n modes code input
  dsimp only
  rw [programFlagCircuit_probability M cap t P F w _ hPattern hZeroOff hFlagsOff hTargetOff
    hZeroSource hFlagsSource hTargetSource hTime hCap ψ]
  apply Finset.sum_congr rfl
  intro a _
  have hPad := paddedBank_eq_iff cap (f (instantiate a w)) (rspCounterWord kept tested won) (hWidth a) hGoalWidth
  have hWords := hCounter a
  dsimp only at hWords
  apply if_congr (hPad.trans ?_) rfl rfl
  rw [hWords, rspCounterWord_eq_iff]

/-- Conditioning on the physical counter flag retains the exact unnormalized
state of the original quantum payload. No message or report is shown to
the payload as an additional quantum input. -/
theorem rspCounterFlag_effect {m width size payloadWidth : ℕ}
    (cap t clip C₀ d κ L bits n kept tested won : ℕ) (modes : List RSPComputationMode)
    (code input : Str) (tapeWire : Fin size ↪ Fin width) (reports : List (List (Fin width)))
    (P : ProgramLayout m width (Padded.width M.toTM2ComputableAux cap t))
    (F : NativeLiteralMatch.Layout m) (payload : Fin payloadWidth ↪ Fin width)
    (V : ClassicalVerifier) (hClip : V.msgBound input = clip)
    (hTape : ∀ i j, tapeWire i ≠ payload j)
    (hReports : ∀ row ∈ reports, ∀ wire ∈ row, ∀ j, wire ≠ payload j)
    (hPattern : F.pattern = List.ofFn fun i =>
      (P.work (Padded.outputWire M.toTM2ComputableAux cap t i), paddedBank cap (rspCounterWord kept tested won) i))
    (hZeroOff : F.zero ∉ Set.range P.work) (hFlagsOff : ∀ j, F.flags j ∉ Set.range P.work)
    (hTargetOff : F.target ∉ Set.range P.work)
    (hZeroSource : F.zero ∉ Set.range P.source) (hFlagsSource : ∀ j, F.flags j ∉ Set.range P.source)
    (hTargetSource : F.target ∉ Set.range P.source)
    (hTime : M.time.eval (rspCounterTemplate tapeWire reports clip C₀ d κ L bits n modes code input).length ≤ t)
    (hCap : (rspCounterTemplate tapeWire reports clip C₀ d κ L bits n modes code input).length +
      t * pushMax M.tm.m ≤ cap)
    (hWidth : ∀ a : Qubits width,
      (f (instantiate a (rspCounterTemplate tapeWire reports clip C₀ d κ L bits n modes code input))).length ≤ cap)
    (hGoalWidth : (rspCounterWord kept tested won).length ≤ cap)
    (hCounter : ∀ a : Qubits width,
      let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) (List.ofFn (a ∘ tapeWire))
        (reports.map fun row => (row.map a).take clip)
      f (instantiate a (rspCounterTemplate tapeWire reports clip C₀ d κ L bits n modes code input)) =
        rspCounterWord log.retained.length log.tests log.wins)
    (ψ : QState width) (effect : Matrix (Qubits payloadWidth) (Qubits payloadWidth) ℂ) :
    let w := rspCounterTemplate tapeWire reports clip C₀ d κ L bits n modes code input
    let out := runLayered (programFlagCircuit M cap t P F w) (Steane.onRegister P.source ψ)
    (∑ x : Qubits m, if x F.target then
      star (out x) * (embedOp effect (payload.trans P.source) *ᵥ out) x else 0) =
      ∑ a : Qubits width,
        let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) (List.ofFn (a ∘ tapeWire))
          (reports.map fun row => (row.map a).take clip)
        if log.retained.length = kept ∧ log.tests = tested ∧ log.wins = won then
          star (ψ a) * (embedOp effect payload *ᵥ ψ) a else 0 := by
  let w := rspCounterTemplate tapeWire reports clip C₀ d κ L bits n modes code input
  dsimp only
  have hPayload := rspCounterTemplate_payload_free tapeWire reports clip C₀ d κ L bits n modes code input
    V hClip payload hTape hReports
  rw [programFlagCircuit_effect M cap t P F w _ payload hPayload hPattern hZeroOff hFlagsOff hTargetOff
    hZeroSource hFlagsSource hTargetSource hTime hCap ψ effect]
  apply Finset.sum_congr rfl
  intro a _
  have hPad := paddedBank_eq_iff cap (f (instantiate a w)) (rspCounterWord kept tested won) (hWidth a) hGoalWidth
  have hWords := hCounter a
  dsimp only at hWords
  apply if_congr (hPad.trans ?_) rfl rfl
  rw [hWords, rspCounterWord_eq_iff]


/-- Reading the native prefix's original tape and ordered reports cannot
distinguish two assignments that differ only on the retained prover core. -/
theorem rspCounterTemplate_runtime_payload_free {tape size rounds : ℕ} (P : Prover)
    (bank : (i : Fin P.steps.length) → MessageBank (P.steps[i.val]).inW.length tape)
    (source : Fin size ↪ Fin tape) (clip C₀ d κ L bits n : ℕ) (modes : List RSPComputationMode)
    (code input : Str) (V : ClassicalVerifier) (hClip : V.msgBound input = clip) :
    let R := runtimeProver P tape bank
    let data := coherentDataWire R 0 rounds
    let tapeWire := (source.trans (NativePacket.packetWire P.n tape)).trans data
    let payload := (NativePacket.coreWire P.n tape).trans data
    let w := rspCounterTemplate tapeWire (coherentReportWires R 0 rounds) clip C₀ d κ L bits n modes code input
    ∀ x v, instantiate (Steane.replaceBits payload x v) w = instantiate x w := by
  let R := runtimeProver P tape bank
  let data := coherentDataWire R 0 rounds
  let tapeWire := (source.trans (NativePacket.packetWire P.n tape)).trans data
  let payload := (NativePacket.coreWire P.n tape).trans data
  have hTape (i : Fin size) (j : Fin P.n) : tapeWire i ≠ payload j := by
    intro h
    have hEq := congrArg Fin.val (data.injective h)
    change P.n + (source i).val = j.val at hEq
    have hj := j.isLt
    omega
  have hRows (row : List (Fin (coherentWidth R 0 rounds))) (hr : row ∈ coherentReportWires R 0 rounds)
      (wire : Fin (coherentWidth R 0 rounds)) (hw : wire ∈ row) (j : Fin P.n) : wire ≠ payload j :=
    coherentReportWires_offData R 0 rounds row hr wire hw (NativePacket.coreWire P.n tape j)
  exact rspCounterTemplate_payload_free tapeWire (coherentReportWires R 0 rounds) clip C₀ d κ L bits n modes code input
    V hClip payload hTape hRows

end QSampVerif.HNTest
