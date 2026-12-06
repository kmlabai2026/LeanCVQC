import Theorems.Lem_QSampVerif_ProtocolNativeLiteralTargetReadout
import Theorems.Lem_QSampVerif_ProtocolTargetRetainedFourPads

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 14700
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode TriorthogonalCCZ
open NativeFixedTranscript
open scoped Classical Matrix

attribute [local irreducible] protocolScale

private noncomputable def retainedTargetGuardedOutput
    {v ambient lam : ℕ} {C : TargetCircuit} (P : Prover) (hOut : C.outW.Nodup)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start cap : ℕ) (π : Equiv.Perm (Positions v)) (chart : TargetSelectedPhysicalInput v lam C ambient)
    (pads : TargetPhysicalPadInput v lam C) (orders : (TargetCCZIndex lam C × Fin 3) → Bool)
    (past : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (z : Qubits C.outW.length) : ℂ :=
  let count := (targetReadRounds lam C).length
  if ∀ j < count, targetReadPadWidth v lam C j ≤ min cap (nativePacketProverStep P (start+j)).outW.length then
    ∑ d : TargetStrictGateTape lam C, ∑ a : Path P start count,
      let o := targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz orders
      let cb (tr : Transcript) := (chart.command split tracks o (protocolFourGateSlots lam C)
        (protocolFourReportSlots lam C) (tr.length-start)).take cap
      let b := (d.withOutput z).padRefinement orders
      let mask := (targetOriginalNativeReadPadTapeEquiv hOut π split tracks b (pads.tape π split tracks b)).1
      let K := adaptivePathKraus P cb start count a past
      if (targetNativePauliPath_adaptive π cap b z P cb start a past).passes 0 count mask then (K * ρ * Kᴴ).trace else 0
  else 0

private theorem retainedTargetGuardedOutput_prefix
    {v ambient lam : ℕ} {C : TargetCircuit} (P : Prover) (hOut : C.outW.Nodup)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start cap : ℕ) (π : Equiv.Perm (Positions v)) (chart : TargetSelectedPhysicalInput v lam C ambient)
    (pads : TargetPhysicalPadInput v lam C) (orders : (TargetCCZIndex lam C × Fin 3) → Bool)
    (left right : Transcript) (hLen : left.length = right.length)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (z : Qubits C.outW.length) :
    retainedTargetGuardedOutput P hOut split tracks start cap π chart pads orders left ρ z =
      retainedTargetGuardedOutput P hOut split tracks start cap π chart pads orders right ρ z := by
  unfold retainedTargetGuardedOutput
  dsimp only
  split
  next _ =>
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro a _
    let b := (d.withOutput z).padRefinement orders
    let o := targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz orders
    let send (j : ℕ) := (chart.command split tracks o (protocolFourGateSlots lam C)
      (protocolFourReportSlots lam C) (j-start)).take cap
    let mask := (targetOriginalNativeReadPadTapeEquiv hOut π split tracks b (pads.tape π split tracks b)).1
    exact targetNativeSelectedPath_trace_prefix_congr π cap b z P send start left right hLen a mask ρ
  next _ => rfl

/-- The literal target effect on every incoming density is the same on
accepted continuations with the same physical record and retained
packet keys. The complete strict original target guards are preserved. -/
theorem protocolNativeLiteralTargetReadout_eq_of_selectedInput
    {context bank seed retained offset : Str → Str}
    (V beforeCCZ prior : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (P : Prover)
    (leftTape rightTape : Str) (left right : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (z : Qubits C.outW.length) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let ambient := (Pprep lam C).n
    let cap := V.msgBound x
    let start := prior.rounds x
    let count := (targetReadRounds lam C).length
    let next (tape : Str) (tr : Transcript) := (V.next (V.view x tape tr)).take cap
    let output (tape : Str) (tr : Transcript) := V.output (V.view x tape tr)
    let orders (tape : Str) (i : TargetCCZIndex lam C × Fin 3) := targetCCZSecretOrder
      (targetInstructionRosterBase lam C i.1.val.val) (protocolDistillationOrderTable lam C (offset x).length tape) i.2
    ∀ (L M : TargetAcceptedLayout v depth ambient lam C)
      (R T : NativeCCZRun v depth ambient) (hJobsR : R.jobs = protocolPreparationJobs lam C)
      (hJobsT : T.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (s t : NativeCCZKeyState v)
      (initialL initialR : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))),
      let viewData (B : TargetAcceptedLayout v depth ambient lam C) (U : NativeCCZRun v depth ambient)
          (tape : Str) (past : Transcript) (k : NativeCCZKeyState v)
          (initial : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))) :=
        ∀ tr, past <+: tr → let view := V.view x tape tr
          (prior.output (prior.view x tape (tr.take start))).isSome = true ∧
          U.stateAt split tracks (beforeCCZ.rounds x) cap tr = some k ∧
          retained view = encOpt (some k.verifierState.code) ∧
          bank view = tup [wireList (List.ofFn (flatTrapPermutation U.π)),tup U.roster] ∧
          seed view = tup ((targetInitialLiveGeometry v depth lam C).rows B.place initial)
      R.π = T.π →
      L.selectedPadInput R hJobsR hDepth s initialL = M.selectedPadInput T hJobsT hDepth t initialR →
      L.perm = flatTrapPermutation R.π → M.perm = flatTrapPermutation T.π →
      L.roster = R.roster → M.roster = T.roster →
      L.selectedPhysicalInput R hJobsR hDepth s = M.selectedPhysicalInput T hJobsT hDepth t →
      orders leftTape = orders rightTape → left.length = start → right.length = start →
      offset x = unary (offset x).length → viewData L R leftTape left s initialL → viewData M T rightTape right t initialR →
      nativeAcceptedOutput P (next leftTape) (output leftTape) start count left ρ (List.ofFn z) =
        nativeAcceptedOutput P (next rightTape) (output rightTape) start count right ρ (List.ofFn z) := by
  intro x μ v depth ambient cap start count next output orders L M R T hJobsR hJobsT hDepth s t initialL initialR viewData
    hPerm hPads hPermL hPermR hRosterL hRosterR hChart hOrder hLenL hLenR hOffset hViewL hViewR
  let lChart := L.selectedPhysicalInput R hJobsR hDepth s
  let rChart := M.selectedPhysicalInput T hJobsT hDepth t
  let lPad := L.selectedPadInput R hJobsR hDepth s initialL
  let rPad := M.selectedPadInput T hJobsT hDepth t initialR
  let E := Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))
  let width := (compiledTargetCircuit lam C).outW.length
  have hDecodeL := targetNativeAcceptedOutput_compiled_decode lam C P (next leftTape) (output leftTape) start count left ρ z
  have hDecodeR := targetNativeAcceptedOutput_compiled_decode lam C P (next rightTape) (output rightTape) start count right ρ z
  have hReplayL : nativeAcceptedOutput P (next leftTape) (fun tr => nativeOutputWord width (output leftTape tr))
      start count left ρ (E z) = retainedTargetGuardedOutput P hOut split tracks start cap R.π lChart lPad (orders leftTape) left ρ z :=
    protocolNativeLiteralTargetReadout_guardedPaths V beforeCCZ prior Pprep hContext hSeed split tracks
      hRuntime lam C hOut leftTape left P ρ z L R hJobsR hDepth s initialL hPermL hRosterL hLenL hOffset hViewL
  have hReplayR : nativeAcceptedOutput P (next rightTape) (fun tr => nativeOutputWord width (output rightTape tr))
      start count right ρ (E z) = retainedTargetGuardedOutput P hOut split tracks start cap T.π rChart rPad (orders rightTape) right ρ z :=
    protocolNativeLiteralTargetReadout_guardedPaths V beforeCCZ prior Pprep hContext hSeed split tracks
      hRuntime lam C hOut rightTape right P ρ z M T hJobsT hDepth t initialR hPermR hRosterR hLenR hOffset hViewR
  have hEq : retainedTargetGuardedOutput P hOut split tracks start cap R.π lChart lPad (orders leftTape) left ρ z =
      retainedTargetGuardedOutput P hOut split tracks start cap T.π rChart rPad (orders rightTape) right ρ z := by
    have hc : lChart = rChart := hChart
    have hp : lPad = rPad := hPads
    rw [hc,hp,hPerm,hOrder]
    exact retainedTargetGuardedOutput_prefix P hOut split tracks start cap T.π rChart rPad
      (orders rightTape) left right (hLenL.trans hLenR.symm) ρ z
  exact hDecodeL.symm.trans (hReplayL.trans (hEq.trans (hReplayR.symm.trans hDecodeR)))

/-- Pair the original target continuation when the two lower ledgers select the same physical packets and effective keys. -/
theorem protocolNativeLiteralTargetReadout_eq_of_retainedFourBank
    {context bank seed retained offset : Str → Str}
    (V beforeCCZ prior : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (P : Prover)
    (leftTape rightTape : Str) (left right : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (z : Qubits C.outW.length) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let ambient := (Pprep lam C).n
    let cap := V.msgBound x
    let start := prior.rounds x
    let count := (targetReadRounds lam C).length
    let next (tape : Str) (tr : Transcript) := (V.next (V.view x tape tr)).take cap
    let output (tape : Str) (tr : Transcript) := V.output (V.view x tape tr)
    let orders (tape : Str) (i : TargetCCZIndex lam C × Fin 3) := targetCCZSecretOrder
      (targetInstructionRosterBase lam C i.1.val.val) (protocolDistillationOrderTable lam C (offset x).length tape) i.2
    ∀ (L M : TargetAcceptedLayout v depth ambient lam C)
      (R T : NativeCCZRun v depth ambient) (hJobsR : R.jobs = protocolPreparationJobs lam C)
      (hJobsT : T.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (s : NativeCCZKeyState v)
      (initial : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))),
      let viewData (B : TargetAcceptedLayout v depth ambient lam C) (U : NativeCCZRun v depth ambient)
          (tape : Str) (past : Transcript) :=
        ∀ tr, past <+: tr → let view := V.view x tape tr
          (prior.output (prior.view x tape (tr.take start))).isSome = true ∧
          U.stateAt split tracks (beforeCCZ.rounds x) cap tr = some s ∧
          retained view = encOpt (some s.verifierState.code) ∧
          bank view = tup [wireList (List.ofFn (flatTrapPermutation U.π)),tup U.roster] ∧
          seed view = tup ((targetInitialLiveGeometry v depth lam C).rows B.place initial)
      L.RetainedFourBankEq M → R.RetainedKeysEq T →
      L.perm = flatTrapPermutation R.π → M.perm = flatTrapPermutation T.π →
      L.roster = R.roster → M.roster = T.roster →
      L.selectedPhysicalInput R hJobsR hDepth s = M.selectedPhysicalInput T hJobsT hDepth s →
      orders leftTape = orders rightTape → left.length = start → right.length = start →
      offset x = unary (offset x).length → viewData L R leftTape left → viewData M T rightTape right →
      nativeAcceptedOutput P (next leftTape) (output leftTape) start count left ρ (List.ofFn z) =
        nativeAcceptedOutput P (next rightTape) (output rightTape) start count right ρ (List.ofFn z) := by
  intro x μ v depth ambient cap start count next output orders L M R T hJobsR hJobsT hDepth s initial viewData
    hBank hRun hPermL hPermR hRosterL hRosterR hChart hOrder hLenL hLenR hOffset hViewL hViewR
  have hPads := hBank.selectedPadInput R T hJobsR hJobsT hDepth s hRosterL hRosterR hRun initial
  exact protocolNativeLiteralTargetReadout_eq_of_selectedInput V beforeCCZ prior Pprep hContext hSeed split tracks
    hRuntime lam C hOut P leftTape rightTape left right ρ z L M R T hJobsR hJobsT hDepth s s initial initial
    hRun.perm hPads hPermL hPermR hRosterL hRosterR hChart hOrder hLenL hLenR hOffset hViewL hViewR

end QSampVerif.HNTest.NativeMeasurement
