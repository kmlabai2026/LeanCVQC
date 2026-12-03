import Theorems.Lem_QSampVerif_RSPSyntheticArena
import Theorems.Lem_QSampVerif_NativeAdaptiveDistinguisher
import Theorems.Lem_QSampVerif_NativeJointReadoutFlag
import Theorems.Lem_QSampVerif_ProtocolTargetViewCallbacks

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 11000

namespace QSampVerif.HNTest.SyntheticSuffixData

open QAlgorithms QAlgorithms.Complexity Turing
open NativeFixedTranscript BoundedStackExecution E261Clock NativeTapeTemplate NativePacket AdaptiveArena
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

variable {header : ℕ} (A : SyntheticSuffixData header)

/-- The terminal option is read from the original packed callback output. -/
noncomputable def terminalDecision (finish : Str → Str) (tr : Transcript) : Option Str :=
  targetVerifierOption (finish (rspProtectedSyntheticReplayRequest A.common A.later A.row A.padding A.messageCap tr))

private noncomputable def finishTime {f : Str → Str} (P : Prover) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    (rounds : ℕ) : ℕ :=
  M.time.eval (A.inputBudget P rounds)

private noncomputable def finishCapacity {f : Str → Str} (P : Prover) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    (rounds : ℕ) (D : QDistinguisher) : ℕ :=
  A.inputBudget P rounds+(A.finishTime P M rounds)*pushMax M.tm.m+D.inW.length+1

/-- Exact terminal quantum test for the physical relative suffix arena.
The supplied callback produces the canonical encoded decision. The native
circuits run the submitted quantum distinguisher and flag joint acceptance. -/
theorem scheduledSuffix_terminal_distinguisher {send clipped finish normalized : Str → Str} (P : Prover)
    (M : TM2ComputableInPolyTime (id : Str → Str) id clipped) [∀ k, Fintype (M.tm.Γ k)]
    (MF : TM2ComputableInPolyTime (id : Str → Str) id normalized) [∀ k, Fintype (MF.tm.Γ k)]
    (hClip : ∀ (cap : ℕ) (request : Str), clipped (tup [unary cap,request]) = (send request).take cap)
    (hFinish : ∀ request, normalized request = encOpt (targetVerifierOption (finish request)))
    (D : QDistinguisher) (hD : D.inW.Nodup) (rounds : ℕ) (hRounds : P.steps.length ≤ rounds)
    (a : Qubits header) (ψ : QState P.n) :
    let endCap := A.finishCapacity P MF rounds D
    let endTime := A.finishTime P MF rounds
    let endWork := Padded.width MF.toTM2ComputableAux endCap endTime
    let cap := A.stackCapacity P M rounds
    let t := A.stackTime P M rounds
    let block := Padded.width M.toTM2ComputableAux cap t+(P.size+4+endWork)
    let tape := tapeWidth P header block
    let T := A.scheduledSuffix P M hClip rounds endWork hRounds
    let L := terminalLayout P header block endWork (by dsimp only [block]; omega)
    let terminal := A.terminalInput P rounds
    let hPos : 0 < endCap := by unfold endCap finishCapacity; omega
    let hFit : D.inW.length ≤ 2*endCap := by unfold endCap finishCapacity; omega
    let place := packetWire D.n (P.n+tape)
    let stages := T.circuit 0 rounds ++ Steane.embedCircuit (packetWire P.n tape) (programCircuit MF endCap endTime L terminal)
    let mid := Steane.embedCircuit place stages ++ packedDistinguisher D hD (AdaptiveTapeSchedule.distinguisherBank (P := P) MF D endCap endTime L hFit)
    let testV := place (packetWire P.n tape (AdaptiveTapeSchedule.terminalAnswer MF endCap endTime L hPos))
    let testD := coreWire D.n (P.n+tape) D.outWire
    let hDisjoint : testV ≠ testD := by
      intro he
      have hv := congrArg Fin.val he
      change D.n+_ = D.outWire.val at hv
      omega
    let complete := Steane.embedCircuit (coreWire (D.n+(P.n+tape)) 1) mid ++ jointReadoutFlag testV testD hDisjoint
    let initial := withPacket (Steane.onRegister place (withPacket ψ (cleanTape P block a))) (fun _ => false)
    numInstr complete ≤ rounds*stageGateBound P cap (numInstr (Padded.circuit M.toTM2ComputableAux cap t))+
      (4*endCap+numInstr (Padded.circuit MF.toTM2ComputableAux endCap endTime))+
      D.inW.length+numInstr D.circ+37 ∧
    (∑ x : Qubits (D.n+(P.n+tape)+1), if x (packetWire (D.n+(P.n+tape)) 1 0) then
        ‖runLayered complete initial x‖^2 else 0) =
      ∑ p : Path P 0 rounds,
        let leaf := adaptivePath P T.next 0 rounds p (T.read 0 (cleanTape P block a)) ψ
        let o := A.terminalDecision finish leaf.1
        if o.isSome then D.accept o * bornWeight leaf.2 else 0 := by
  intro endCap endTime endWork cap t block tape T L terminal hPos hFit place stages mid testV testD hDisjoint complete initial
  constructor
  · have hStages := A.scheduledSuffix_numInstr_le P M hClip rounds endWork hRounds
    have hEnd := programCircuit_numInstr_le MF endCap endTime L terminal
    have hRead := packedDistinguisher_size_le D hD (AdaptiveTapeSchedule.distinguisherBank (P := P) MF D endCap endTime L hFit)
    have hFlag := jointReadoutFlag_size_le testV testD hDisjoint
    have hAdd {n : ℕ} (u v : Layered n) : numInstr (u++v) = numInstr u+numInstr v := by simp [numInstr]
    change numInstr (Steane.embedCircuit (coreWire (D.n+(P.n+tape)) 1)
      (Steane.embedCircuit place (T.circuit 0 rounds ++ Steane.embedCircuit (packetWire P.n tape) (programCircuit MF endCap endTime L terminal)) ++
        packedDistinguisher D hD (AdaptiveTapeSchedule.distinguisherBank (P := P) MF D endCap endTime L hFit)) ++
      jointReadoutFlag testV testD hDisjoint) ≤ _
    simp only [hAdd,NativeRoutedLookup.embedCircuit_numInstr]
    change numInstr (T.circuit 0 rounds) ≤ rounds*stageGateBound P cap (numInstr (Padded.circuit M.toTM2ComputableAux cap t)) at hStages
    omega
  let initialRead := protectedInitialRecord (A.measuredTape P block) (A.bellTape P block)
  let next := syntheticReplayNext send A.common A.later A.row A.padding A.messageCap
  let DRaw := fullReportTape P header block
  have hReady : T.ready 0 (cleanTape P block a) := cleanTape_ready P block a
  have hTime : MF.time.eval terminal.length ≤ endTime := by
    exact time_monotone MF.time (A.terminalInput_le_budget P rounds)
  have hCap : terminal.length+endTime*pushMax MF.tm.m ≤ endCap := by
    have h := A.terminalInput_le_budget P rounds
    change terminal.length ≤ A.inputBudget P rounds at h
    change terminal.length + A.finishTime P MF rounds * pushMax MF.tm.m ≤ A.finishCapacity P MF rounds D
    unfold finishCapacity
    omega
  have hFresh (b : Qubits tape) (h : T.ready rounds b) (j : Fin endWork) : b (L.work j) = false :=
    h rounds le_rfl _ (terminalWork_blank P header block endWork rounds _ hRounds j)
  have hLoad (b : Qubits tape) (_ : T.ready rounds b) :
      normalized (instantiate (b ∘ L.source) terminal) = encOpt (A.terminalDecision finish (T.read rounds b)) := by
    have hRoute := A.terminalInput_route P block rounds
    change liftSyntheticTemplate L.source terminal = _ at hRoute
    rw [← instantiate_liftSyntheticTemplate L.source terminal b,hRoute,
      instantiate_rspProtectedSyntheticReplayRequest DRaw next rounds A.messageCap A.common A.later A.row A.padding
        (A.measuredTape P block) (A.bellTape P block) b,hFinish]
    rfl
  have hKeep (b : Qubits tape) (z : Qubits endWork) : T.read rounds (Steane.replaceBits L.work b z) = T.read rounds b := by
    change DRaw.replay next initialRead rounds (Steane.replaceBits L.work b z) = DRaw.replay next initialRead rounds b
    apply DRaw.replay_replaceBits next initialRead rounds L.work b z
    · have hb : Steane.replaceBits L.work b z ∘ headerTape (header := header) P block = b ∘ headerTape (header := header) P block := by
        funext j
        have hlt : (headerTape (header := header) P block j).val < header := j.isLt
        have hBound : (headerTape (header := header) P block j).val < recordWidth P header := hlt.trans_le (Nat.le_add_right ..)
        exact Steane.replaceBits_outside L.work b z _ (terminalWork_off_records P header block endWork _ _ hBound)
      simp only [initialRead,protectedInitialRecord,measuredTape,bellTape,instantiate_liftSyntheticTemplate,hb]
    · intro j _ s hs p
      exact terminalWork_off_records P header block endWork _ _ (dst_lt_records P header block j s hs p)
  have hDist := T.circuit_terminal_distinguisher MF 0 rounds (cleanTape P block a) hReady ψ (A.terminalDecision finish)
    D hD endCap endTime L terminal hPos hFit hTime hCap (by simpa only [Nat.zero_add] using hFresh)
    (by simpa only [Nat.zero_add] using hLoad) (by simpa only [Nat.zero_add] using hKeep)
  let y := runLayered mid (Steane.onRegister place (withPacket ψ (cleanTape P block a)))
  have hRun : runLayered complete initial = runLayered (jointReadoutFlag testV testD hDisjoint) (withPacket y (fun _ => false)) := by
    change runLayered (Steane.embedCircuit (coreWire (D.n+(P.n+tape)) 1) mid++jointReadoutFlag testV testD hDisjoint) _ = _
    rw [show runLayered (Steane.embedCircuit (coreWire (D.n+(P.n+tape)) 1) mid++jointReadoutFlag testV testD hDisjoint) initial =
      runLayered (jointReadoutFlag testV testD hDisjoint) (runLayered (Steane.embedCircuit (coreWire (D.n+(P.n+tape)) 1) mid) initial)
      from List.foldl_append]
    unfold initial y
    rw [withPacket_embed]
  rw [hRun,jointReadoutFlag_probability]
  exact hDist

end QSampVerif.HNTest.SyntheticSuffixData
