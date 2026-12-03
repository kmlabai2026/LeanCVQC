import Theorems.Lem_QSampVerif_NativeTapeProgram
import Theorems.Lem_QSampVerif_NativeRuntimeResponse

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7600

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Turing
open BoundedStackExecution E261Clock NativeTapeTemplate
open NativePacket (coreWire packetWire withPacket)
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

variable {f : Str → Str}
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

/-- Read the padded output of a reversible callback as a prover message.
The original input slots, including repeated destinations, are left in
their submitted order. -/
noncomputable def adaptiveProgramBank {n tape width : ℕ} (s : RoundStep n)
    (cap t : ℕ) (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t))
    (scratch : Fin (s.inW.length+4) ↪ Fin tape) (hSize : s.inW.length ≤ 2*cap)
    (hOff : ∀ j, scratch j ∉ Set.range L.work) : MessageBank s.inW.length tape where
  input := ((Fin.castLEEmb hSize).trans (Padded.outputWire M.toTM2ComputableAux cap t)).trans L.work
  scratch := scratch
  apart := by
    intro i j h
    exact hOff j ⟨_,h⟩

/-- Run one classical callback on the protected prior report tape, then
run and record the actual quantum response on the original core. -/
noncomputable def adaptiveProgramRound {n tape width : ℕ} (s : RoundStep n)
    (cap t : ℕ) (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t))
    (w : Template width) (scratch : Fin (s.inW.length+4) ↪ Fin tape) (hSize : s.inW.length ≤ 2*cap)
    (hOff : ∀ j, scratch j ∉ Set.range L.work) : Layered (n+tape+s.outW.length) :=
  let prepare := Steane.embedCircuit (packetWire n tape) (programCircuit M cap t L w)
  Steane.embedCircuit (coreWire (n+tape) s.outW.length) prepare ++
    runtimeRecord s (adaptiveProgramBank M s cap t L scratch hSize hOff)

/-- In every original raw-reply fiber, the compiled callback and the
quantum step implement the literal projected response. The challenge,
protected history and loader scratch are preserved outside the
callback's new work box. -/
theorem adaptiveProgramRound_fiber {n tape width : ℕ} (s : RoundStep n)
    (cap t : ℕ) (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t))
    (w : Template width) (scratch : Fin (s.inW.length+4) ↪ Fin tape) (hSize : s.inW.length ≤ 2*cap)
    (hOff : ∀ j, scratch j ∉ Set.range L.work)
    (a : Qubits tape) (ψ : QState n) (hZero : ∀ j, a (L.work j) = false)
    (hScratch : ∀ j, a (scratch j) = false)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap) :
    let msg := f (instantiate (a ∘ L.source) w)
    ∃ b : Qubits tape,
      (∀ j, j ∉ Set.range L.work → b j = a j) ∧
      (∀ j, b (L.source j) = a (L.source j)) ∧
      ∀ x : Qubits (n+tape+s.outW.length),
        let report := x ∘ packetWire (n+tape) s.outW.length
        let core := x ∘ coreWire (n+tape) s.outW.length
        runLayered (adaptiveProgramRound M s cap t L w scratch hSize hOff) (withPacket (withPacket ψ a) (fun _ => false)) x =
          withPacket (response (some s) msg ψ report) b core := by
  intro msg
  obtain ⟨z,hProg,hOut⟩ := programCircuit_basis M cap t L w a hZero hTime hCap
  let b := Steane.replaceBits L.work a z
  have hFixed (j : Fin tape) (hj : j ∉ Set.range L.work) : b j = a j :=
    Steane.replaceBits_outside L.work a z j hj
  have hRead (j : Fin width) : b (L.source j) = a (L.source j) :=
    hFixed _ (fun ⟨k,hk⟩ => L.disjoint j k hk.symm)
  refine ⟨b,hFixed,hRead,?_⟩
  let bank := adaptiveProgramBank M s cap t L scratch hSize hOff
  have hReady (i : Fin s.inW.length) : b (bank.input i) = (padEnc msg).getD i.val false := by
    let wire := Padded.outputWire M.toTM2ComputableAux cap t (Fin.castLEEmb hSize i)
    change b (L.work wire) = _
    rw [show b (L.work wire) = z wire from Steane.replaceBits_inside L.work a z wire]
    exact congrFun hOut (Fin.castLEEmb hSize i)
  have hClean (j : Fin (s.inW.length+4)) : b (bank.scratch j) = false :=
    (hFixed _ (hOff j)).trans (hScratch j)
  intro x report core
  have hCompute : runLayered (Steane.embedCircuit (packetWire n tape) (programCircuit M cap t L w))
      (withPacket ψ a) = withPacket ψ b :=
    NativePacket.withPacket_compute _ a b hProg ψ
  have hAppend {m : ℕ} (u v : Layered m) (state : QState m) :
      runLayered (u++v) state = runLayered v (runLayered u state) := List.foldl_append
  simp only [adaptiveProgramRound,hAppend]
  rw [NativePacket.withPacket_embed,hCompute]
  exact runtimeRecord_fiber s bank msg b ψ hReady hClean x

/-- The callback's physical instruction count adds to the original
response and report-copy costs. -/
theorem adaptiveProgramRound_numInstr_le {n tape width : ℕ} (s : RoundStep n)
    (cap t : ℕ) (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t))
    (w : Template width) (scratch : Fin (s.inW.length+4) ↪ Fin tape) (hSize : s.inW.length ≤ 2*cap)
    (hOff : ∀ j, scratch j ∉ Set.range L.work) :
    numInstr (adaptiveProgramRound M s cap t L w scratch hSize hOff) ≤
      4*cap + numInstr (Padded.circuit M.toTM2ComputableAux cap t) +
        (s.inW.length*(3+35*(126*(s.inW.length+1)+92)) + numInstr s.circ + s.outW.length) := by
  have hAdd {m : ℕ} (left right : Layered m) : numInstr (left++right) = numInstr left+numInstr right := by
    simp [numInstr]
  simp only [adaptiveProgramRound,hAdd,NativeRoutedLookup.embedCircuit_numInstr]
  exact Nat.add_le_add (programCircuit_numInstr_le M cap t L w) (runtimeRecord_numInstr_le s _)

/-- Combining the reversible callback with the original response and
the fresh report copy yields a valid native word. -/
theorem adaptiveProgramRound_valid {n tape width : ℕ} (s : RoundStep n)
    (cap t : ℕ) (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t))
    (w : Template width) (scratch : Fin (s.inW.length+4) ↪ Fin tape) (hSize : s.inW.length ≤ 2*cap)
    (hOff : ∀ j, scratch j ∉ Set.range L.work) :
    ∀ l ∈ adaptiveProgramRound M s cap t L w scratch hSize hOff, LayerOk l := by
  intro l hl
  unfold adaptiveProgramRound runtimeRecord at hl
  rw [List.mem_append,List.mem_append] at hl
  rcases hl with h | h | h
  · exact NativeRoutedLookup.embedCircuit_valid _ _
      (NativeRoutedLookup.embedCircuit_valid _ _ (programCircuit_valid M cap t L w)) _ h
  · exact NativeRoutedLookup.embedCircuit_valid _ _ (runtimeResponse_valid s _) _ h
  · change l ∈ NativeWireGather.circuit _ at h
    exact NativeWireGather.circuit_valid _ _ h

end QSampVerif.NativeFixedTranscript
