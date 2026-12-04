import Theorems.Lem_QSampVerif_NativeSourceBellTerminalEvent
import Theorems.Lem_QSampVerif_NativeSourceFormatterBudget
import Theorems.Lem_QSampVerif_NativeBoundedStackBudget

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open Turing NativeTapeTemplate BoundedStackExecution E261Clock HonestSourceEval
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- Compile the original score and Bell guard on a finite alphabet,
uniformly in the protected readout ports and the clipped raw reply. -/
theorem nativeSourceLoggedBellGuard_finiteMachine :
    ∃ f : Str → Str, ∃ M : TM2ComputableInPolyTime (id : Str → Str) id f,
      ∃ _ : ∀ j, Fintype (M.tm.Γ j),
      ∀ {tape : ℕ} (C₀ d K side N : ℕ) [NeZero side] (request : ℕ → RSPAttemptRequest)
        (label : ℕ → Fin 9 → Fin tape) (raw : Template tape) (a : Qubits tape),
        let log := nativeSourceProtectedLog K N request (fun i j => a (label i j))
        let w := nativeSourceLoggedBellGuardTemplate C₀ d K side N request label raw
        f (instantiate a w) = unary (rspAttemptChecks C₀ d K log && rspTagReplyAccepted side log (instantiate a raw)).toNat := by
  obtain ⟨f,M,h⟩ := nativeSourceLoggedBellGuardTemplate_machine
  exact ⟨f,FiniteStackAlphabet.normalize M,FiniteStackAlphabet.normalizeAlphabet M,h⟩

private def nativeSourceBellProgramLayout (input work : ℕ) : ProgramLayout (input+work) input work where
  source := coreWire input work
  work := packetWire input work
  disjoint i j h := by
    have hVal := congrArg Fin.val h
    change i.val = input+j.val at hVal
    omega

/-- The canonical Bell block preserves every protected source row,
keeps the literal raw Bell reply, and computes the exact original
combined score and Bell decision before the later native suffix. -/
theorem nativeSourceCanonicalBell_run {n size : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (C₀ d K side N bound : ℕ) [NeZero side] (request : ℕ → RSPAttemptRequest)
    (label : ℕ → Fin 9 → Fin size) (s : RoundStep n) (msg : Str) (budget : ℕ)
    (hFormat : ∀ {input : ℕ} (ports : ℕ → Fin 9 → Fin input) (raw : Template input) (a : Qubits input),
      let log := nativeSourceProtectedLog K N request (fun i j => a (ports i j))
      let w := nativeSourceLoggedBellGuardTemplate C₀ d K side N request ports raw
      f (instantiate a w) = unary (rspAttemptChecks C₀ d K log && rspTagReplyAccepted side log (instantiate a raw)).toNat) :
    let r := s.outW.length
    let time := M.time.eval budget
    let cap := nativeSourceFormatterCapacity M budget
    let work := Padded.width M.toTM2ComputableAux cap time
    let tape := size+r+work
    let L := nativeSourceBellProgramLayout (size+r) work
    let source := (coreWire size r).trans L.source
    let bell := packetWire size r
    let dst := bell.trans L.source
    let ports := fun i j => coreWire size r (label i j)
    let raw := nativeSourceBellRawTemplate bell bound
    let w := nativeSourceLoggedBellGuardTemplate C₀ d K side N request ports raw
    w.length ≤ budget →
    ∃ ok : Fin tape, let C := nativeSourceFixedReply s msg dst ++ Steane.embedCircuit (packetWire n tape) (programCircuit M cap time L w)
      ∀ record : Qubits size,
        let a := Steane.replaceBits source (fun _ => false) record
        let log := nativeSourceProtectedLog K N request (fun i j => record (label i j))
        let pass (u : Qubits r) := rspAttemptChecks C₀ d K log && rspTagReplyAccepted side log ((List.ofFn u).take bound)
        ∃ write : Qubits r → Qubits tape, Function.Injective write ∧
          (∀ u, write u ∘ dst = u ∧ write u ∘ source = record ∧ write u ok = pass u) ∧
          ∀ ψ : QState n, runLayered C (withPacket ψ a) =
            ∑ u : Qubits r, withPacket (response (some s) msg ψ u) (write u) := by
  intro r time cap work tape L source bell dst ports raw w hBudget
  have hGuard := nativeSourceFormatterCapacity_guard M w hBudget
  have hPos : 0 < cap := lt_of_lt_of_le (by decide : 0 < 36) hGuard.2.2
  let ok := AdaptiveTapeSchedule.terminalAnswer M cap time L hPos
  refine ⟨ok,?_⟩
  intro C record a log pass
  have hSourceBell (i : Fin size) (j : Fin r) : source i ≠ dst j := by
    intro h
    have hVal := congrArg Fin.val (L.source.injective h)
    change i.val = size+j.val at hVal
    omega
  have hRaw : ∀ j, a (dst j) = false :=
    fun j => Steane.replaceBits_outside source _ record _ (fun ⟨i,h⟩ => hSourceBell i j h)
  have hWork : ∀ j, a (L.work j) = false :=
    fun j => Steane.replaceBits_outside source _ record _ (fun ⟨i,h⟩ => L.disjoint (coreWire size r i) j h)
  have hDst : ∀ j, dst j ∉ Set.range L.work := fun j ⟨i,h⟩ => L.disjoint (bell j) i h.symm
  have hFresh : ∀ j, L.work j ∉ Set.range dst := fun j ⟨i,h⟩ => L.disjoint (bell i) j h
  have hLabel : ∀ i j, L.source (ports i j) ∉ Set.range dst :=
    fun i j ⟨k,h⟩ => hSourceBell (label i j) k h.symm
  have hTemplate (u : Qubits r) : instantiate (Steane.replaceBits dst a u ∘ L.source) raw = (List.ofFn u).take bound :=
    nativeSourceBellRawTemplate_value L.source bell bound a u
  obtain ⟨write,hRead,hKeeps,hReplay⟩ := nativeSourceTapeBellFinish_run M L C₀ d K side N bound request
    ports s msg dst raw a hPos hRaw hWork hDst hFresh hLabel hGuard.1 hGuard.2.1 hTemplate (hFormat ports raw)
  have hLog : (fun i j => a (L.source (ports i j))) = fun i j => record (label i j) := by
    funext i j
    exact Steane.replaceBits_inside source _ record (label i j)
  have hInjective : Function.Injective write := by
    intro u v h
    exact ((hRead u).1).symm.trans ((congrArg (fun x => x ∘ dst) h).trans (hRead v).1)
  refine ⟨write,hInjective,fun u => ⟨(hRead u).1,?_,?_⟩,hReplay⟩
  · funext i
    exact (hKeeps u (source i) (fun ⟨j,h⟩ => L.disjoint (coreWire size r i) j h.symm)
      (fun ⟨j,h⟩ => hSourceBell i j h.symm)).trans (Steane.replaceBits_inside source _ record i)
  · simpa only [hLog,log,pass,ok] using (hRead u).2

/-- Compile the literal original Bell reply, its score guard, and the
protected reply readout with a common polynomial resource bound. -/
theorem nativeSourceCanonicalBell_placedCircuit :
    ∃ wires gates : Polynomial ℕ, ∀ {n size : ℕ}
      (C₀ d K side N bound : ℕ) [NeZero side] (request : ℕ → RSPAttemptRequest)
      (label : ℕ → Fin 9 → Fin size) (s : RoundStep n) (msg : Str) (budget : ℕ),
      let raw := nativeSourceBellRawTemplate (packetWire size s.outW.length) bound
      let w := nativeSourceLoggedBellGuardTemplate C₀ d K side N request
        (fun i j => coreWire size s.outW.length (label i j)) raw
      w.length ≤ budget → size+s.outW.length ≤ budget →
      n+numInstr s.circ+s.outW.length ≤ budget →
      ∃ tape, ∃ B : Layered (n+tape), ∃ source : Fin size ↪ Fin tape,
        ∃ dst : Fin s.outW.length ↪ Fin tape, ∃ ok : Fin tape,
        tape ≤ wires.eval budget ∧ numInstr B ≤ gates.eval budget ∧ (∀ l ∈ B, LayerOk l) ∧
        ∀ record : Qubits size,
          let a := Steane.replaceBits source (fun _ => false) record
          let log := nativeSourceProtectedLog K N request (fun i j => record (label i j))
          let pass (u : Qubits s.outW.length) := rspAttemptChecks C₀ d K log &&
            rspTagReplyAccepted side log ((List.ofFn u).take bound)
          ∃ write : Qubits s.outW.length → Qubits tape, Function.Injective write ∧
            (∀ u, write u ∘ dst = u ∧ write u ∘ source = record ∧ write u ok = pass u) ∧
            ∀ ψ : QState n, runLayered B (withPacket ψ a) =
              ∑ u : Qubits s.outW.length, withPacket (response (some s) msg ψ u) (write u) := by
  obtain ⟨f,M,hAlphabet,hFormat⟩ := nativeSourceLoggedBellGuard_finiteMachine
  let _ : ∀ j, Fintype (M.tm.Γ j) := hAlphabet
  obtain ⟨W,G,hPadded⟩ := Padded.boundedCircuit_polynomials M
  obtain ⟨C,hCap⟩ := nativeSourceFormatterCapacity_polynomial M
  let X : Polynomial ℕ := Polynomial.X
  let largest := C+M.time
  refine ⟨X+W.comp largest,X+4*C+G.comp largest,?_⟩
  intro n size C₀ d K side N bound hSide request label s msg budget raw w hW hSize hReply
  let r := s.outW.length
  let time := M.time.eval budget
  let cap := nativeSourceFormatterCapacity M budget
  let work := Padded.width M.toTM2ComputableAux cap time
  let tape := size+r+work
  let L := nativeSourceBellProgramLayout (size+r) work
  let source := (coreWire size r).trans L.source
  let dst := (packetWire size r).trans L.source
  let program := programCircuit M cap time L w
  let B := nativeSourceFixedReply s msg dst ++ Steane.embedCircuit (packetWire n tape) program
  obtain ⟨ok,hReplay⟩ := nativeSourceCanonicalBell_run M C₀ d K side N bound request label s msg budget
    (fun ports raw a => hFormat C₀ d K side N request ports raw a) hW
  have hLargest : largest.eval budget = cap+time := by
    simp only [largest,Polynomial.eval_add,cap,time,hCap]
  obtain ⟨hWork,hGates⟩ := hPadded (largest.eval budget) cap time
    (by rw [hLargest]; omega) (by rw [hLargest]; omega)
  refine ⟨tape,B,source,dst,ok,?_,?_,?_,hReplay⟩
  · simp only [tape,X,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_comp]
    exact Nat.add_le_add hSize hWork
  · have hAppend (U V : Layered (n+tape)) : numInstr (U++V) = numInstr U+numInstr V := by
      simp [numInstr]
    dsimp only [B]
    rw [hAppend,NativeRoutedLookup.embedCircuit_numInstr]
    simp only [X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_comp,Polynomial.eval_ofNat]
    have hProgram := programCircuit_numInstr_le M cap time L w
    have hStep := (nativeSourceFixedReply_size s msg dst).trans hReply
    rw [← hCap budget]
    change numInstr (nativeSourceFixedReply s msg dst)+numInstr program ≤
      budget+4*cap+G.eval (largest.eval budget)
    change numInstr program ≤ 4*cap+numInstr (Padded.circuit M.toTM2ComputableAux cap time) at hProgram
    omega
  · intro layer h
    rcases List.mem_append.mp h with h | h
    · exact nativeSourceFixedReply_valid s msg dst layer h
    · exact NativeRoutedLookup.embedCircuit_valid _ _ (programCircuit_valid M cap time L w) layer h

end QSampVerif.HNTest.NativeLabel
