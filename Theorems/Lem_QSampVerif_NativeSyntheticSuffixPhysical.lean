import Theorems.Lem_QSampVerif_RSPSyntheticTerminalArena
import Theorems.Lem_QSampVerif_NativeAcceptedDistinguisherEffect

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.SyntheticSuffixData

open QAlgorithms QAlgorithms.Complexity Turing
open NativeFixedTranscript BoundedStackExecution E261Clock NativeTapeTemplate NativePacket AdaptiveArena
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private theorem header_le_arena (P : Prover) (header block : ℕ) : header ≤ tapeWidth P header block :=
  (Nat.le_add_right ..).trans (Nat.le_add_right ..)

private def protectedCoreHeader (P : Prover) (header block : ℕ) :
    Fin (P.n+header) ↪ Fin (P.n+tapeWidth P header block) :=
  Fin.castLEEmb (Nat.add_le_add_left (header_le_arena P header block) P.n)

/-- The exact live-core and copied header inputs to the compiled
suffix. The verifier work, distinguisher, and answer wire start clean. -/
def protectedSuffixInputPlacement (P : Prover) (header block d : ℕ) :
    Fin (P.n+header) ↪ Fin (d+(P.n+tapeWidth P header block)+1) :=
  (protectedCoreHeader P header block).trans ((packetWire d (P.n+tapeWidth P header block)).trans
    (coreWire (d+(P.n+tapeWidth P header block)) 1))

private theorem protectedCoreHeader_onRegister {header : ℕ} (P : Prover) (block : ℕ)
    (a : Qubits header) (ψ : QState P.n) :
    withPacket ψ (cleanTape P block a) = Steane.onRegister (protectedCoreHeader P header block) (withPacket ψ a) := by
  classical
  let e := protectedCoreHeader P header block
  let t := tapeWidth P header block
  funext x
  have hCore : x ∘ coreWire P.n t = (x ∘ e) ∘ coreWire P.n header := rfl
  have hHead (j : Fin header) : e (packetWire P.n header j) = packetWire P.n t ⟨j.val,j.isLt.trans_le (header_le_arena P header block)⟩ := rfl
  have hRange (i : Fin (P.n+t)) : i ∈ Set.range e ↔ i.val < P.n+header := by
    constructor
    · rintro ⟨j,rfl⟩
      exact j.isLt
    · intro hi
      exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
  have hRecord : x ∘ packetWire P.n t = cleanTape P block a ↔
      Steane.outsideZero e x ∧ (x ∘ e) ∘ packetWire P.n header = a := by
    constructor
    · intro h
      constructor
      · intro i hi
        have hBound := Nat.le_of_not_gt (fun hz => hi ((hRange i).mpr hz))
        let j : Fin t := ⟨i.val-P.n,by have := i.isLt; omega⟩
        have hj : packetWire P.n t j = i := by apply Fin.ext; change P.n+(i.val-P.n)=i.val; omega
        have hBit := congrFun h j
        change x (packetWire P.n t j) = _ at hBit
        rw [hj] at hBit
        change x i = (if h : j.val < header then a ⟨j.val,h⟩ else false) at hBit
        exact hBit.trans (dif_neg (by change ¬i.val-P.n < header; omega))
      · funext j
        change x (e (packetWire P.n header j)) = a j
        rw [hHead]
        have hBit := congrFun h (⟨j.val,j.isLt.trans_le (header_le_arena P header block)⟩ : Fin t)
        exact hBit.trans (dif_pos j.isLt)
    · rintro ⟨hZero,hHeadRecord⟩
      funext j
      by_cases hj : j.val < header
      · have h := congrFun hHeadRecord (⟨j.val,hj⟩ : Fin header)
        change x (e (packetWire P.n header ⟨j.val,hj⟩)) = a ⟨j.val,hj⟩ at h
        rw [hHead] at h
        change x (packetWire P.n t j) = if h : j.val < header then a ⟨j.val,h⟩ else false
        rw [dif_pos hj]
        exact h
      · change x (packetWire P.n t j) = if h : j.val < header then a ⟨j.val,h⟩ else false
        rw [dif_neg hj]
        apply hZero
        intro hi
        have hh := (hRange _).mp hi
        change P.n+j.val < P.n+header at hh
        exact hj (by omega)
  change (if x ∘ packetWire P.n t = cleanTape P block a then ψ (x ∘ coreWire P.n t) else 0) =
    (if Steane.outsideZero e x then withPacket ψ a (x ∘ e) else 0)
  simp only [hRecord,hCore,withPacket,ite_and]

/-- The input used in the physical suffix proof is exactly the original
live state and protected header installed at the stated addresses. -/
theorem protectedSuffixInputPlacement_init {header : ℕ} (P : Prover) (block d : ℕ)
    (a : Qubits header) (ψ : QState P.n) :
    withPacket (Steane.onRegister (packetWire d (P.n+tapeWidth P header block)) (withPacket ψ (cleanTape P block a)))
      (fun _ : Fin 1 => false) = Steane.onRegister (protectedSuffixInputPlacement P header block d) (withPacket ψ a) := by
  rw [Steane.withPacket_zero_onRegister,protectedCoreHeader_onRegister,Steane.onRegister_comp,Steane.onRegister_comp]
  rfl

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
