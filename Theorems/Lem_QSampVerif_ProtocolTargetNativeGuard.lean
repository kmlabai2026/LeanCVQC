import Theorems.Lem_QSampVerif_ProtocolTargetNativePauliPath
import Theorems.Lem_QSampVerif_ProtocolTargetPairedOutput

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode Distillation CCZInjection TriorthogonalCCZ NativeFixedTranscript RealCompilerLayout

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev PadWord (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k) × NativeMeasuredWord (m k)

private theorem nativeReadGuard_cast {m : ℕ → ℕ} {ambient a b : ℕ}
    (R : NativePacketReadPath ambient m) (e : a = b) (p : PadWord m a) :
    (R.select b (R.raw b) + ((Equiv.cast (congrArg (PadWord m) e)) p).1 ∈ R.accept b) ↔
      R.select a (R.raw a) + p.1 ∈ R.accept a := by
  cases e
  rfl

/-- The literal target guard contains every scheduled read once, grouped
by its original logical gate and terminal output. -/
theorem targetNativePauliPath_passes_byInstruction {v lam ambient : ℕ} {C : TargetCircuit}
    (R : NativePacketReadPath ambient (targetReadPadWidth v lam C))
    (mask : ∀ k, PadWord (targetReadPadWidth v lam C) k) :
    let m := targetReadPadWidth v lam C
    let count := (targetReadRounds lam C).length
    let table (i : Fin count) : PadWord m (0+i.val) :=
      (Equiv.cast (congrArg (PadWord m) (Nat.zero_add i.val).symm)) (mask i.val)
    let test (j : ℕ) := R.select j (R.raw j)+(mask j).1 ∈ R.accept j
    R.passes 0 count (futureUseMasksEquiv m 0 count table) ↔
      (∀ (i : Fin (compiledTargetWord lam C).length) (q : Fin (Width lam C)),
        (compiledTargetWord lam C)[i] = .h q → test (targetReadGateStart lam C i.val)) ∧
      (∀ (i : Fin (compiledTargetWord lam C).length) (a b d : Fin (Width lam C)),
        (compiledTargetWord lam C)[i] = .ccz a b d → ∀ s : Fin 10, test (targetReadGateStart lam C i.val+s.val)) ∧
      (∀ i : Fin (targetTerminalWires lam C).length,
        test (targetReadGateStart lam C (compiledTargetWord lam C).length+i.val)) := by
  intro m count table test
  refine (R.passes_table 0 count table).trans ?_
  have hTest (i : Fin count) : (R.select (0+i.val) (R.raw (0+i.val)) + (table i).1 ∈ R.accept (0+i.val)) ↔
      test i.val := nativeReadGuard_cast R (Nat.zero_add i.val).symm (mask i.val)
  refine (forall_congr' hTest).trans ?_
  constructor
  · intro h
    have hAt {j : ℕ} {r : TargetReadRound} (e : (targetReadRounds lam C)[j]? = some r) : test j :=
      h ⟨j,(List.getElem?_eq_some_iff.mp e).choose⟩
    exact ⟨fun i q he => hAt (targetReadRound_hadamard lam C i q he),
      fun i a b d he s => hAt (targetReadRound_ccz lam C i a b d s he),
      fun i => hAt (targetReadRound_terminal lam C i)⟩
  · rintro ⟨hH,hC,hZ⟩ i
    obtain ⟨j,q,hGate,he,_⟩ | ⟨j,a,b,d,s,hGate,he,_⟩ | ⟨j,he,_⟩ := targetReadRound_cases_at lam C i
    · exact he.symm ▸ hH j q hGate
    · exact he.symm ▸ hC j a b d hGate s
    · exact he.symm ▸ hZ j

private theorem nativeTerminal_ofFn_cast {a b : ℕ} (h : a = b) {X : Type*} (f : Fin b → X) :
    List.ofFn (fun i : Fin a => f (Fin.cast h i)) = List.ofFn f := by
  subst b
  rfl

/-- The actual terminal decoder on the verifier view is the complete
list of strict tests on the same clipped native reply words. -/
theorem targetTerminalDecodeFromTranscript_literalGuard {v : ℕ} (lam : ℕ) (C : TargetCircuit)
    (start cap : ℕ) (π : Equiv.Perm (Positions v))
    (keys : Fin (targetTerminalWires lam C).length → Pad (Positions v))
    (tr : Transcript) (reply : Fin (targetTerminalWires lam C).length → Str)
    (hReply : ∀ i : Fin (targetTerminalWires lam C).length,
      (tr.getD (protocolTargetTerminalStart start lam C+i.val) ([],[])).2.take cap = reply i)
    (output : Qubits C.outW.length) :
    targetTerminalDecodeFromTranscript lam C start cap π keys tr = some (List.ofFn output) ↔
      ∀ i, (if 3*7^v ≤ (reply i).length then
        MeasurementBasis.z.decode v π (keys i) (nativeRawPacket (reports := 1) (fun j => (reply i).getD j.val false) 0)
        else none) = some (output (Fin.cast (targetTerminalWires_length lam C) i)) := by
  rw [targetTerminalDecodeFromTranscript,targetTerminalOutput_eq_some_iff]
  rw [← nativeTerminal_ofFn_cast (targetTerminalWires_length lam C) output,List.map_ofFn,List.ofFn_inj,funext_iff]
  simp only [hReply,Function.comp_apply]

/-- The original verifier accepts the literal output word exactly when
the reached live table is present and all of its terminal packets pass. -/
theorem targetFinalOutputOnLiveTable_literalGuard {v ambient : ℕ} (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit)
    (start : ℕ) (tape : Str) (tr : Transcript) (π : Equiv.Perm (Positions v)) (current : Option Str)
    (hOutput : TargetFinalOutputOnLiveTable (ambient := ambient) V lam C start tape tr π current)
    (live : List Str) (place : Fin (targetTerminalWires lam C).length → Fin (3*7^v) → Fin ambient)
    (keys : Fin (targetTerminalWires lam C).length → Pad (Positions v))
    (hLive : ∀ i : Fin (targetTerminalWires lam C).length, ((targetTerminalWires lam C)[i]).val < live.length)
    (hRows : ∀ i : Fin (targetTerminalWires lam C).length,
      live[((targetTerminalWires lam C)[i]).val]'(hLive i) = targetLivePacket (place i) (keys i))
    (hCurrent : current = none ∨ current = some (tup live))
    (reply : Fin (targetTerminalWires lam C).length → Str)
    (hReply : ∀ i : Fin (targetTerminalWires lam C).length,
      (tr.getD (protocolTargetTerminalStart start lam C+i.val) ([],[])).2.take (V.msgBound (commonInput lam C)) = reply i)
    (output : Qubits C.outW.length) :
    V.output (V.view (commonInput lam C) tape tr) = some (List.ofFn output) ↔
      current = some (tup live) ∧
      ∀ i, (if 3*7^v ≤ (reply i).length then
        MeasurementBasis.z.decode v π (keys i) (nativeRawPacket (reports := 1) (fun j => (reply i).getD j.val false) 0)
        else none) = some (output (Fin.cast (targetTerminalWires_length lam C) i)) := by
  rcases hCurrent with hNone | hSome
  · rw [hOutput.1 hNone,hNone]
    simp
  · rw [hOutput.2 live place keys hLive hSome hRows]
    simpa only [hSome,true_and] using
      targetTerminalDecodeFromTranscript_literalGuard lam C start (V.msgBound (commonInput lam C)) π keys tr reply hReply output

end QSampVerif
