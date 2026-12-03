import Theorems.Lem_QSampVerif_NativeAdaptiveReportTape
import Theorems.Lem_QSampVerif_NativeAdaptiveProgramRound

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7600

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Turing
open BoundedStackExecution E261Clock NativeTapeTemplate
open NativePacket (coreWire packetWire withPacket)
open scoped Classical Matrix

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

variable {f : Str → Str}
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

/-- The native callback, original response, and raw report copy all use a
common fixed-width tape. Later callbacks can read this round's reports. -/
noncomputable def adaptiveRoundIntoTape {n tape width : ℕ} (s : RoundStep n)
    (cap t : ℕ) (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t))
    (w : Template width) (scratch : Fin (s.inW.length+4) ↪ Fin tape) (hSize : s.inW.length ≤ 2*cap)
    (hOff : ∀ j, scratch j ∉ Set.range L.work) (dst : Fin s.outW.length ↪ Fin tape) : Layered (n+tape) :=
  Steane.embedCircuit (packetWire n tape) (programCircuit M cap t L w) ++
    runtimeResponse s (adaptiveProgramBank M s cap t L scratch hSize hOff) ++
    NativeWireGather.circuit (reportIntoTapeLayout s.outW dst)

/-- One adaptive native stage is the coherent sum of the original raw
branches, with a separate stored record for each branch. The complete
callback and report copy preserve every other classical bit. -/
theorem adaptiveRoundIntoTape_sum {n tape width : ℕ} (s : RoundStep n)
    (cap t : ℕ) (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t))
    (w : Template width) (scratch : Fin (s.inW.length+4) ↪ Fin tape) (hSize : s.inW.length ≤ 2*cap)
    (hOff : ∀ j, scratch j ∉ Set.range L.work)
    (dst : Fin s.outW.length ↪ Fin tape) (hDstOff : ∀ j, dst j ∉ Set.range L.work)
    (a : Qubits tape) (hZero : ∀ j, a (L.work j) = false) (hScratch : ∀ j, a (scratch j) = false)
    (hDst : ∀ j, a (dst j) = false) (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap) :
    let msg := f (instantiate (a ∘ L.source) w)
    ∃ b : Qubits tape,
      (∀ raw : Qubits s.outW.length, ∀ j, j ∉ Set.range L.work → j ∉ Set.range dst → Steane.replaceBits dst b raw j = a j) ∧
      ∀ ψ : QState n, runLayered (adaptiveRoundIntoTape M s cap t L w scratch hSize hOff dst) (withPacket ψ a) =
        ∑ raw : Qubits s.outW.length, withPacket (response (some s) msg ψ raw) (Steane.replaceBits dst b raw) := by
  intro msg
  obtain ⟨z,hProg,hOut⟩ := programCircuit_basis M cap t L w a hZero hTime hCap
  let b := Steane.replaceBits L.work a z
  have hFixed (j : Fin tape) (hj : j ∉ Set.range L.work) : b j = a j :=
    Steane.replaceBits_outside L.work a z j hj
  let bank := adaptiveProgramBank M s cap t L scratch hSize hOff
  have hReady (i : Fin s.inW.length) : b (bank.input i) = (padEnc msg).getD i.val false := by
    let wire := Padded.outputWire M.toTM2ComputableAux cap t (Fin.castLEEmb hSize i)
    change b (L.work wire) = _
    rw [show b (L.work wire) = z wire from Steane.replaceBits_inside L.work a z wire]
    exact congrFun hOut (Fin.castLEEmb hSize i)
  have hClean (j : Fin (s.inW.length+4)) : b (bank.scratch j) = false :=
    (hFixed _ (hOff j)).trans (hScratch j)
  have hReport (j : Fin s.outW.length) : b (dst j) = false := (hFixed _ (hDstOff j)).trans (hDst j)
  refine ⟨b,fun raw j h₁ h₂ => (Steane.replaceBits_outside dst b raw j h₂).trans (hFixed j h₁),?_⟩
  intro ψ
  have hCompute : runLayered (Steane.embedCircuit (packetWire n tape) (programCircuit M cap t L w))
      (withPacket ψ a) = withPacket ψ b :=
    NativePacket.withPacket_compute _ a b hProg ψ
  have hAppend {m : ℕ} (u v : Layered m) (state : QState m) :
      runLayered (u++v) state = runLayered v (runLayered u state) := List.foldl_append
  simp only [adaptiveRoundIntoTape,hAppend,hCompute]
  rw [runtimeResponse_run s bank msg b ψ hReady hClean]
  funext x
  rw [reportIntoTape_fiber s.outW dst _ b hReport x,Finset.sum_apply]
  let raw : Qubits s.outW.length := (x ∘ packetWire n tape) ∘ dst
  rw [Finset.sum_eq_single raw]
  · rfl
  · intro other _ hOther
    have hTape : x ∘ packetWire n tape ≠ Steane.replaceBits dst b other := by
      intro he
      apply hOther
      funext i
      exact ((congrFun he (dst i)).trans (Steane.replaceBits_inside dst b other i)).symm
    simp only [NativePacket.withPacket,if_neg hTape]
  · simp

/-- The same-width controller has the stated callback and original
response gate cost, plus one CNOT per raw report cell. -/
theorem adaptiveRoundIntoTape_numInstr_le {n tape width : ℕ} (s : RoundStep n)
    (cap t : ℕ) (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t))
    (w : Template width) (scratch : Fin (s.inW.length+4) ↪ Fin tape) (hSize : s.inW.length ≤ 2*cap)
    (hOff : ∀ j, scratch j ∉ Set.range L.work) (dst : Fin s.outW.length ↪ Fin tape) :
    numInstr (adaptiveRoundIntoTape M s cap t L w scratch hSize hOff dst) ≤
      4*cap+numInstr (Padded.circuit M.toTM2ComputableAux cap t) +
        (s.inW.length*(3+35*(126*(s.inW.length+1)+92))+numInstr s.circ)+s.outW.length := by
  have hAdd {m : ℕ} (left right : Layered m) : numInstr (left++right) = numInstr left+numInstr right := by simp [numInstr]
  simp only [adaptiveRoundIntoTape,hAdd,NativeRoutedLookup.embedCircuit_numInstr]
  exact Nat.add_le_add (Nat.add_le_add (programCircuit_numInstr_le M cap t L w) (runtimeResponse_numInstr_le s _))
    (reportIntoTape_cost _ _)

theorem adaptiveRoundIntoTape_valid {n tape width : ℕ} (s : RoundStep n)
    (cap t : ℕ) (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t))
    (w : Template width) (scratch : Fin (s.inW.length+4) ↪ Fin tape) (hSize : s.inW.length ≤ 2*cap)
    (hOff : ∀ j, scratch j ∉ Set.range L.work) (dst : Fin s.outW.length ↪ Fin tape) :
    ∀ l ∈ adaptiveRoundIntoTape M s cap t L w scratch hSize hOff dst, LayerOk l := by
  intro l hl
  simp only [adaptiveRoundIntoTape,List.mem_append] at hl
  rcases hl with (hl | hl) | hl
  · exact NativeRoutedLookup.embedCircuit_valid _ _ (programCircuit_valid M cap t L w) _ hl
  · exact runtimeResponse_valid s _ _ hl
  · exact NativeWireGather.circuit_valid _ _ hl

end QSampVerif.NativeFixedTranscript
