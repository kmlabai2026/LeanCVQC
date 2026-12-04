import Theorems.Lem_QSampVerif_RSPSyntheticTerminalArena
import Theorems.Lem_QSampVerif_NativeAcceptedDistinguisherEffect

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.SyntheticSuffixData

open QAlgorithms QAlgorithms.Complexity Turing
open NativeFixedTranscript BoundedStackExecution E261Clock NativeTapeTemplate NativePacket AdaptiveArena
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private theorem scheduledSuffix_read_initial {header : ℕ} (A : SyntheticSuffixData header) (P : Prover)
    {send clipped : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id clipped) [∀ k, Fintype (M.tm.Γ k)]
    (hClip : ∀ (cap : ℕ) (request : Str), clipped (tup [unary cap,request]) = (send request).take cap)
    (rounds reserve : ℕ) (hRounds : P.steps.length ≤ rounds) (a : Qubits header) :
    let block := Padded.width M.toTM2ComputableAux (A.stackCapacity P M rounds) (A.stackTime P M rounds)+(P.size+4+reserve)
    (A.scheduledSuffix P M hClip rounds reserve hRounds).read 0 (cleanTape P block a) =
      protectedInitialRecord A.measured A.bell a := by
  intro block
  change protectedInitialRecord (A.measuredTape P block) (A.bellTape P block) (cleanTape P block a) = _
  have h : cleanTape P block a ∘ headerTape (header := header) P block = a := by
    funext j
    change (if hj : j.val < header then a ⟨j.val,hj⟩ else false) = a j
    exact dif_pos j.isLt
  simp only [protectedInitialRecord,measuredTape,bellTape,instantiate_liftSyntheticTemplate,h]

/-- A single native circuit implements the complete post-Bell physical
continuation from the protected retained records and original prover
core. Its circuit, address space and initial layout are uniform over
the original transcript, private tape and incoming quantum state. -/
theorem compile_original_suffix_uniformTape {header : ℕ} (A : SyntheticSuffixData header)
    {send clipped finish normalized : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id clipped) [∀ k, Fintype (M.tm.Γ k)]
    (MF : TM2ComputableInPolyTime (id : Str → Str) id normalized) [∀ k, Fintype (MF.tm.Γ k)]
    (hClip : ∀ (cap : ℕ) (request : Str), clipped (tup [unary cap,request]) = (send request).take cap)
    (hFinish : ∀ request, normalized request = encOpt (targetVerifierOption (finish request)))
    (D : QDistinguisher) (hD : D.inW.Nodup) (V : ClassicalVerifier) (P : Prover)
    (start rounds width : ℕ) :
    let Q := boundedRelativeProver P start rounds
    let endTime := MF.time.eval (A.inputBudget Q rounds)
    let endCap := A.inputBudget Q rounds+endTime*pushMax MF.tm.m+D.inW.length+1
    let cap := A.stackCapacity Q M rounds
    let t := A.stackTime Q M rounds
    let block := Padded.width M.toTM2ComputableAux cap t+(Q.size+4+Padded.width MF.toTM2ComputableAux endCap endTime)
    let n := tapeWidth Q header block
    let full := D.n+(Q.n+n)+1
    let finishWire := packetWire (D.n+(Q.n+n)) 1 0
    let init (a : Qubits header) (ψ : QState P.n) : QState full :=
      withPacket (Steane.onRegister (packetWire D.n (Q.n+n)) (withPacket ψ (cleanTape Q block a))) (fun _ => false)
    ∃ G : Layered full,
      (∀ l ∈ G, LayerOk l) ∧
      numInstr G ≤ rounds*stageGateBound Q cap (numInstr (Padded.circuit M.toTM2ComputableAux cap t))+
        (4*endCap+numInstr (Padded.circuit MF.toTM2ComputableAux endCap endTime))+
        D.inW.length+numInstr D.circ+37 ∧
      ∀ (x tape : Str) (a : Qubits header) (left : Transcript) (ψ : QState P.n),
        let right := protectedInitialRecord A.measured A.bell a
        (∀ tail : Transcript, tail.length < rounds →
          (∃ extra : Transcript, (tail++extra).length = rounds ∧ (V.output (V.view x tape (left++tail++extra))).isSome = true) →
          (V.next (V.view x tape (left++tail))).take (V.msgBound x) =
            syntheticReplayNext send A.common A.later A.row A.padding A.messageCap (right++tail)) →
        (∀ tail : Transcript, tail.length = rounds → V.output (V.view x tape (left++tail)) = A.terminalDecision finish (right++tail)) →
        (∀ tail : Transcript, tail.length = rounds → ∀ s, V.output (V.view x tape (left++tail)) = some s → s.length = width) →
        (∑ y : Qubits full, if y finishWire then ‖runLayered G (init a ψ) y‖^2 else 0) =
          acceptedExpectation D (fun s => (verifierAcceptedSuffix V P x tape start rounds left (Matrix.vecMulVec ψ (star ψ)) s).re) := by
  intro Q endTime endCap cap t block n full finishWire init
  let endWork := Padded.width MF.toTM2ComputableAux endCap endTime
  have hRound := boundedRelativeProver_steps_le P start rounds
  let T := A.scheduledSuffix Q M hClip rounds endWork hRound
  let L := terminalLayout Q header block endWork (by dsimp only [block,endWork]; omega)
  let terminal := A.terminalInput Q rounds
  have hPos : 0 < endCap := by dsimp only [endCap]; omega
  have hFit : D.inW.length ≤ 2*endCap := by dsimp only [endCap]; omega
  let place := packetWire D.n (Q.n+n)
  let stages := T.circuit 0 rounds ++ Steane.embedCircuit (packetWire Q.n n) (programCircuit MF endCap endTime L terminal)
  let mid := Steane.embedCircuit place stages ++ packedDistinguisher D hD (AdaptiveTapeSchedule.distinguisherBank (P := Q) MF D endCap endTime L hFit)
  let testV := place (packetWire Q.n n (AdaptiveTapeSchedule.terminalAnswer MF endCap endTime L hPos))
  let testD := coreWire D.n (Q.n+n) D.outWire
  have hOff : testV ≠ testD := by
    intro he
    have hv := congrArg Fin.val he
    change D.n+_ = D.outWire.val at hv
    omega
  let cmp := Steane.embedCircuit (coreWire (D.n+(Q.n+n)) 1) mid ++ jointReadoutFlag testV testD hOff
  refine ⟨singletonLayers cmp,singletonLayers_layerOk _,?_,?_⟩
  · rw [singletonLayers_numInstr]
    exact (A.scheduledSuffix_terminal_distinguisher Q M MF hClip hFinish D hD rounds hRound (fun _ => false) 0).1
  intro x tape a left ψ right hSend hOutput hWidth
  have hRaw := (A.scheduledSuffix_terminal_distinguisher Q M MF hClip hFinish D hD rounds hRound a ψ).2
  change (∑ y : Qubits full, if y finishWire then ‖runLayered cmp (init a ψ) y‖^2 else 0) =
    ∑ p : Path Q 0 rounds, let leaf := adaptivePath Q T.next 0 rounds p (T.read 0 (cleanTape Q block a)) ψ
      let o := A.terminalDecision finish leaf.1
      if o.isSome then D.accept o * bornWeight leaf.2 else 0 at hRaw
  have hInit : T.read 0 (cleanTape Q block a) = right := A.scheduledSuffix_read_initial Q M hClip rounds endWork hRound a
  rw [hInit] at hRaw
  have hOut := acceptedExpectation_relativeDistinguisher D V P x tape start rounds width left right ψ
    (syntheticReplayNext send A.common A.later A.row A.padding A.messageCap) (A.terminalDecision finish) hSend hOutput hWidth
  rw [singletonLayers_run]
  exact hRaw.trans hOut.symm

/-- Specialize the uniform circuit to one original source tape. -/
theorem compile_original_suffix {header : ℕ} (A : SyntheticSuffixData header)
    {send clipped finish normalized : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id clipped) [∀ k, Fintype (M.tm.Γ k)]
    (MF : TM2ComputableInPolyTime (id : Str → Str) id normalized) [∀ k, Fintype (MF.tm.Γ k)]
    (hClip : ∀ (cap : ℕ) (request : Str), clipped (tup [unary cap,request]) = (send request).take cap)
    (hFinish : ∀ request, normalized request = encOpt (targetVerifierOption (finish request)))
    (D : QDistinguisher) (hD : D.inW.Nodup) (V : ClassicalVerifier) (P : Prover)
    (x tape : Str) (start rounds width : ℕ) :
    let Q := boundedRelativeProver P start rounds
    let endTime := MF.time.eval (A.inputBudget Q rounds)
    let endCap := A.inputBudget Q rounds+endTime*pushMax MF.tm.m+D.inW.length+1
    let cap := A.stackCapacity Q M rounds
    let t := A.stackTime Q M rounds
    let block := Padded.width M.toTM2ComputableAux cap t+(Q.size+4+Padded.width MF.toTM2ComputableAux endCap endTime)
    let n := tapeWidth Q header block
    let full := D.n+(Q.n+n)+1
    let finishWire := packetWire (D.n+(Q.n+n)) 1 0
    let init (a : Qubits header) (ψ : QState P.n) : QState full :=
      withPacket (Steane.onRegister (packetWire D.n (Q.n+n)) (withPacket ψ (cleanTape Q block a))) (fun _ => false)
    ∃ G : Layered full,
      (∀ l ∈ G, LayerOk l) ∧
      numInstr G ≤ rounds*stageGateBound Q cap (numInstr (Padded.circuit M.toTM2ComputableAux cap t))+
        (4*endCap+numInstr (Padded.circuit MF.toTM2ComputableAux endCap endTime))+
        D.inW.length+numInstr D.circ+37 ∧
      ∀ (a : Qubits header) (left : Transcript) (ψ : QState P.n),
        let right := protectedInitialRecord A.measured A.bell a
        (∀ tail : Transcript, tail.length < rounds →
          (∃ extra : Transcript, (tail++extra).length = rounds ∧ (V.output (V.view x tape (left++tail++extra))).isSome = true) →
          (V.next (V.view x tape (left++tail))).take (V.msgBound x) =
            syntheticReplayNext send A.common A.later A.row A.padding A.messageCap (right++tail)) →
        (∀ tail : Transcript, tail.length = rounds → V.output (V.view x tape (left++tail)) = A.terminalDecision finish (right++tail)) →
        (∀ tail : Transcript, tail.length = rounds → ∀ s, V.output (V.view x tape (left++tail)) = some s → s.length = width) →
        (∑ y : Qubits full, if y finishWire then ‖runLayered G (init a ψ) y‖^2 else 0) =
          acceptedExpectation D (fun s => (verifierAcceptedSuffix V P x tape start rounds left (Matrix.vecMulVec ψ (star ψ)) s).re) := by
  dsimp only
  obtain ⟨G,hValid,hSize,hRun⟩ := A.compile_original_suffix_uniformTape M MF hClip hFinish D hD V P start rounds width
  exact ⟨G,hValid,hSize,hRun x tape⟩

end QSampVerif.HNTest.SyntheticSuffixData
