import Theorems.Lem_QSampVerif_ProtocolTargetReadPadTape
import Theorems.Lem_QSampVerif_NativePacketCompletePaths

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation TriorthogonalCCZ RealCompilerLayout
open NativeFixedTranscript
open scoped Classical

/-- Extract only the verifier's packet from the complete original
reply. All bytes stay in the physical response operator. -/
noncomputable def targetRoundNativeSelector (v cap : ℕ) {reports : ℕ} :
    (r : Option TargetReadRound) → Qubits reports → NativeMeasuredWord (targetRoundPadWidth v r)
  | some (.hadamard _) => targetHadamardNativeSelector v cap
  | some (.ccz _ s) => targetCCZGroupNativeSelector v (nativeUseLayerGroup s) cap
  | some (.terminalZ _) => targetTerminalNativeSelector v cap
  | none => fun _ => 0

/-- The verifier equations for one fixed refinement of the literal
logical and terminal records. -/
noncomputable def targetRoundNativeAccept {v lam : ℕ} {C : TargetCircuit} (π : Equiv.Perm (Positions v))
    (b : TargetPadRefinement lam C) (output : Qubits C.outW.length) :
    (r : Option TargetReadRound) → Finset (NativeMeasuredWord (targetRoundPadWidth v r))
  | some (.hadamard i) => if h : i < (compiledTargetWord lam C).length then
      strictBellWords v 1 π (fun _ => b.hadamard ⟨i,h⟩) else ∅
  | some (.ccz i s) => if h : i < (compiledTargetWord lam C).length then
      nativeUseGroupAcceptSet v π (b.ccz ⟨i,h⟩) (nativeUseLayerGroup s) else ∅
  | some (.terminalZ i) => if h : i < C.outW.length then
      strictUseMeasurementWords MeasurementBasis.z v π (output ⟨i,h⟩) else ∅
  | none => ∅

/-- The native physical suffix uses the actual step, announcement and
complete reply at each round. The hidden refinements only determine its
private strict acceptance fibres. -/
noncomputable def targetNativePauliPath {v lam ambient : ℕ} {C : TargetCircuit} (π : Equiv.Perm (Positions v))
    (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length) :
    NativePacketReadPath ambient (targetReadPadWidth v lam C) where
  step := step
  msg := msg
  raw := raw
  select k := targetRoundNativeSelector v cap ((targetReadRounds lam C)[k]?)
  accept k := targetRoundNativeAccept π b output ((targetReadRounds lam C)[k]?)

/-- The fixed Pauli refinement of an original adaptive target path, with
the actual prover step, full response, and actual verifier announcements. -/
noncomputable def targetNativePauliPath_adaptive {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (P : Prover) (next : Transcript → Str) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length) (tr : Transcript) :
    NativePacketReadPath P.n (targetReadPadWidth v lam C) :=
  let S := NativePacketPathFields.adaptive P next start (targetReadRounds lam C).length a tr
  targetNativePauliPath π cap b output S.step S.msg S.raw

theorem targetNativePauliPath_adaptive_records {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (P : Prover) (next : Transcript → Str) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length) (tr : Transcript)
    (hLen : start+(targetReadRounds lam C).length ≤ P.steps.length) :
    (targetNativePauliPath_adaptive π cap b output P next start a tr).records 0 (targetReadRounds lam C).length =
      adaptiveRecords P next start (targetReadRounds lam C).length a tr := by
  exact NativePacketPathFields.adaptive_readPath_records P next start (targetReadRounds lam C).length a tr hLen
    (fun k => targetRoundNativeSelector v cap ((targetReadRounds lam C)[k]?))
    (fun k => targetRoundNativeAccept π b output ((targetReadRounds lam C)[k]?))

/-- At a literal Hadamard descriptor, the selector and acceptance fibre
are the actual clipped Bell record and its original strict decoder. -/
theorem targetNativePauliPath_hadamard {v lam ambient : ℕ} {C : TargetCircuit} (π : Equiv.Perm (Positions v))
    (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (i : Fin (compiledTargetWord lam C).length) (wire : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h wire)
    (old : Fin (ambientWidth C.n (targetTicketBits lam C)) → Report v × Report v)
    (left right : Report v × Report v) :
    let k := targetReadGateStart lam C i.val
    let path := targetNativePauliPath π cap b output step msg raw
    let r := raw k
    2*(3*7^v) ≤ ((List.ofFn r).take cap).length →
    let pad := (targetHadamardOriginalPadEquiv v π wire (b.hadamard i) (old,left,right)).2
    let hW : 1*(3*7^v+3*7^v) = targetReadPadWidth v lam C k :=
      congrArg (targetRoundPadWidth v) (targetReadRound_hadamard lam C i wire hGate).symm
    let moved := (Equiv.cast (congrArg (fun w => NativeMeasuredWord w × NativeMeasuredWord w) hW)) pad
    path.select k r + moved.1 ∈ path.accept k ↔
      (if 2*(3*7^v) ≤ ((List.ofFn r).take cap).length then
        decodeBell v π (padComponents _ (old wire)) (padComponents _ left)
          (nativeBellRawPair (pairs := 1) (fun j => ((List.ofFn r).take cap).getD j.val false) 0)
        else none) = some (b.hadamard i) := by
  intro k path r hWidth pad hW moved
  let descriptor := (targetReadRounds lam C)[k]?
  have hDesc : descriptor = some (.hadamard i.val) := targetReadRound_hadamard lam C i wire hGate
  have hLift (d : Option TargetReadRound) (e : some (TargetReadRound.hadamard i.val) = d) :
      targetRoundNativeSelector v cap d r +
        ((Equiv.cast (congrArg (fun w => NativeMeasuredWord w × NativeMeasuredWord w)
          (congrArg (targetRoundPadWidth v) e))) pad).1 ∈
        targetRoundNativeAccept π b output d ↔
      targetHadamardNativeSelector v cap r + pad.1 ∈ strictBellWords v 1 π (fun _ => b.hadamard i) := by
    cases e
    dsimp only [targetRoundNativeSelector,targetRoundNativeAccept]
    rw [dif_pos i.isLt]
    rfl
  exact (hLift descriptor hDesc.symm).trans
    (targetHadamardOriginalPadEquiv_accept v cap π wire (b.hadamard i) old left right r hWidth)

private theorem targetRoundNativeTest_cast {v lam reports : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    {d d' : Option TargetReadRound} (e : d = d') (raw : Qubits reports)
    (p : NativeMeasuredWord (targetRoundPadWidth v d) × NativeMeasuredWord (targetRoundPadWidth v d)) :
    (targetRoundNativeSelector v cap d' raw +
        ((Equiv.cast (congrArg (fun w => NativeMeasuredWord w × NativeMeasuredWord w)
          (congrArg (targetRoundPadWidth v) e))) p).1 ∈ targetRoundNativeAccept π b output d') ↔
      targetRoundNativeSelector v cap d raw + p.1 ∈ targetRoundNativeAccept π b output d := by
  cases e
  rfl

/-- The ten scheduled CCZ tests on the complete native transcript
are exactly the strict original selected-bank decoder. -/
theorem targetNativePauliPath_ccz {v lam ambient : ℕ} {C : TargetCircuit} (π : Equiv.Perm (Positions v))
    (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin (compiledTargetWord lam C).length) (op : Fin 3 → Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .ccz (op 0) (op 1) (op 2))
    (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v))
    (old : Fin (ambientWidth C.n (targetTicketBits lam C)) → Report v × Report v)
    (hKey : ∀ j, key (.inl (Fin.natAdd 3 j)) = padComponents _ (old (op j))) :
    let k := targetReadGateStart lam C i.val
    let path := targetNativePauliPath π cap b output step msg raw
    let select := targetCCZOperandEmbedding lam C i op hGate
    let p := targetCCZOriginalUsePads tracks (orderedNativeUseMembers (useDecodedBit (b.ccz i).2.2) (b.order i)) key
    let width (s : Fin 10) := (step (k+s.val)).outW.length
    let reads (s : Fin 10) : Qubits (width s) := raw (k+s.val)
    let pads := (targetCCZCompletePadCut select split tracks π (b.order i) (b.ccz i)).reindex
      (old,targetCCZPhysicalFreshPads key)
    decodeNativeUse split tracks π (originalNativeUseAux p) (originalNativeUseKeys p)
      (targetCCZNativeRawTape v cap width reads) = some (b.ccz i) ↔
    ∀ s : Fin 10,
      let e := (targetReadRound_ccz lam C i (op 0) (op 1) (op 2) s hGate).symm
      let moved : NativeMeasuredWord (targetReadPadWidth v lam C (k+s.val)) ×
          NativeMeasuredWord (targetReadPadWidth v lam C (k+s.val)) :=
        (Equiv.cast (congrArg (fun w => NativeMeasuredWord w × NativeMeasuredWord w)
        (congrArg (targetRoundPadWidth v) e))) (pads.2.1.1 s)
      path.select (k+s.val) (reads s) + moved.1 ∈ path.accept (k+s.val) := by
  intro k path select p width reads pads
  refine (targetCCZCompletePadCut_accept select split tracks π (b.order i) (b.ccz i) key old hKey cap width reads).trans ?_
  apply forall_congr'
  intro s
  let e := (targetReadRound_ccz lam C i (op 0) (op 1) (op 2) s hGate).symm
  dsimp only
  simpa only [path,targetNativePauliPath,targetRoundNativeSelector,targetRoundNativeAccept,dif_pos i.isLt] using
    (targetRoundNativeTest_cast π cap b output e (reads s) (pads.2.1.1 s)).symm

/-- The final Z reply on the actual output wire uses the same original
key and report as the verifier's strict terminal callback. -/
theorem targetNativePauliPath_terminal {v lam ambient : ℕ} {C : TargetCircuit} (π : Equiv.Perm (Positions v))
    (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (i : Fin (targetTerminalWires lam C).length) (p : Report v × Report v) :
    let k := targetReadGateStart lam C (compiledTargetWord lam C).length+i.val
    let path := targetNativePauliPath π cap b output step msg raw
    let r := raw k
    3*7^v ≤ ((List.ofFn r).take cap).length →
    let e := (targetReadRound_terminal lam C i).symm
    let moved : NativeMeasuredWord (targetReadPadWidth v lam C k) × NativeMeasuredWord (targetReadPadWidth v lam C k) :=
      (Equiv.cast (congrArg (fun w => NativeMeasuredWord w × NativeMeasuredWord w)
        (congrArg (targetRoundPadWidth v) e))) ((useReportWord v).prodCongr (useReportWord v) p)
    path.select k r + moved.1 ∈ path.accept k ↔
      (if 3*7^v ≤ ((List.ofFn r).take cap).length then
        MeasurementBasis.z.decode v π (padComponents _ p)
          (nativeRawPacket (reports := 1) (fun j => ((List.ofFn r).take cap).getD j.val false) 0)
        else none) = some (output (Fin.cast (targetTerminalWires_length lam C) i)) := by
  intro k path r hWidth e moved
  have hI : i.val < C.outW.length := by simpa only [targetTerminalWires_length] using i.isLt
  refine (targetRoundNativeTest_cast π cap b output e r ((useReportWord v).prodCongr (useReportWord v) p)).trans ?_
  simp only [targetRoundNativeSelector,targetRoundNativeAccept,dif_pos hI,Equiv.prodCongr_apply,Prod.map]
  exact targetTerminalNativeSelector_accept v cap r π p (output (Fin.cast (targetTerminalWires_length lam C) i)) hWidth

end QSampVerif
