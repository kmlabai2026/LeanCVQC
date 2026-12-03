import Theorems.Lem_QSampVerif_ProtocolFourRosterReplay

set_option autoImplicit false
set_option maxRecDepth 6800
set_option maxHeartbeats 2500000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeRoundSerializer NativeProgramEncoding TriorthogonalCCZ
open Distillation TrapCode NativeFixedTranscript
open scoped Classical

def ProtocolFourRosterRouteSpec (V : ClassicalVerifier) (send fourSend check fourCheck : Str → Str) : Prop :=
  ∀ lam C tape tr i, let x := commonInput lam C
    let view := V.view x tape tr
    let r := protocolFourDistillationRounds lam C
    (i < r → send (tup [view,unary i]) = fourSend (tup [view,unary i])) ∧
    check (tup [view,unary i]) = if i < r then fourCheck (tup [view,unary i]) else [true]

namespace FourRosterReplay

/-- This is exactly the horizon used by the original verifier's dispatch
from the authenticated bank to Four nodes and terminal decorations. -/
theorem original_rounds (lam : ℕ) (C : TargetCircuit) :
    rounds (protocolPreparationJobs lam C) (Nat.clog 2
      ((protocolScale lam C.encode.length)^3+2*(8*protocolScale lam C.encode.length)+1)) =
      protocolFourDistillationRounds lam C := by
  unfold rounds protocolFourDistillationRounds
  rw [fourPreparationJobIndices_length]

set_option maxHeartbeats 4200000 in
/-- The exact physical roster and private keys are available from every
accepted original preparation transcript before the first Four round. -/
theorem of_accepted_front {S : QFHEScheme} {b : ℕ}
    {suffix setup offset config encodeSource geometry physicalBase bank context : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {front V : ClassicalVerifier}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hCap : V.msgBound = front.msgBound)
    (hContext : ProtocolFourRosterContextSpec V offset bank context)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : Transcript) (base ambient : ℕ) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let bits := protocolCoinPrecision μ
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let sourceRounds := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
    let k := protocolCCZRecordedKeys S V lam C boundary tape tr p
    let jobs := protocolPreparationJobs lam C
    let π := protocolPrivatePermutation lam C boundary tape
    let tapes := protocolPreparationRunTapes lam C boundary tape
    let cut := front.rounds x
    geometry x = tup ((protocolPreparationGeometry lam C).map MBQCDimensions.code) →
    physicalBase x = unary base → base+mbqcPlanVertices plans ≤ ambient →
    cut ≤ tr.length → (front.output (front.view x tape (tr.take cut))).isSome = true →
    Nonempty (FourRosterReplay v depth bits base ambient sourceRounds
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π jobs tapes k) ∧
    ∀ q : Transcript, cut ≤ q.length → q.take cut = tr.take cut →
      context (V.view x tape q) = contextWord v depth bits base sourceRounds π jobs tapes k := by
  intro x μ v depth bits boundary plans p sourceRounds k jobs π tapes cut hGeo hBase hWires hFit hPass
  obtain ⟨_,hKeys,hDigits,hContexts⟩ := protocolFour_context_of_accepted hFront hAuth hCap hContext lam C tape tr base ambient
    hGeo hBase hWires hFit hPass
  exact ⟨⟨⟨(protocolPreparationRunTapes_length lam C boundary tape).symm,hWires,hKeys.le,hDigits,
    protocolFourSlots_fit lam C⟩⟩,hContexts⟩

/-- At every position of a complete strict physical Four history, the
literal verifier sends the matching original circuit and accepts each
already consumed reply. The only history input is the actual clipped raw
word at its original absolute round. -/
theorem original_commands {front V : ClassicalVerifier} {context bounds reveal send check fourSend fourCheck : Str → Str}
    {Pprep : ℕ → TargetCircuit → Prover} (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front V reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec V send fourSend check fourCheck) (hFit : ProtocolSharedEvalFits V Pprep)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (past tr : Transcript)
    {v depth bits base sourceRounds : ℕ} {π : Equiv.Perm (Fin (3*7^v))}
    {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base (Pprep lam C).n sourceRounds
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π jobs tapes keys)
    (hRound : rounds jobs depth = protocolFourDistillationRounds lam C)
    (hBounds : bounds (commonInput lam C) = tup [unary (Pprep lam C).n,
      unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)])
    (raw : ∀ i : Fin (rounds jobs depth), Fin 3 → Fin (jobs[job i].resourceRows v) → ZMod 2)
    (hGood : ∀ i, R.ValidReport i (raw i)) :
    let x := commonInput lam C
    let cut := front.rounds x
    let N := rounds jobs depth
    let start := cut+1
    let earlier (i : ℕ) := tr.take (start+i)
    past.length = start → ∀ (hLen : tr.length = start+N), tr.take start = past →
    (front.output (front.view x tape (past.take cut))).isSome = true →
    (∀ q : Transcript, cut ≤ q.length → q.take cut = past.take cut →
      context (V.view x tape q) = contextWord v depth bits base sourceRounds π jobs tapes keys) →
    (∀ i : Fin N, (tr[start+i.val]'(by omega)).2 = List.ofFn (R.physical i (raw i) (hGood i)).shared.reply) →
    (∀ i : Fin N, let row := (R.physical i (raw i) (hGood i)).shared
      (V.next (V.view x tape (earlier i.val))).take (V.msgBound x) =
        evalProgram (Pprep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) row.circuit row.dataFits) ∧
    (∀ t ≤ protocolFourAndGadgetRounds lam C, N ≤ t → ∀ q : Transcript,
      q.length = start+t → q.take (start+N) = tr → V.output (V.view x tape q) = some [] ∧
        V.next (V.view x tape q) = (if t < protocolFourAndGadgetRounds lam C then send (tup [V.view x tape q,unary t]) else [])) := by
  intro x cut N start earlier hPast hLen hTake hFront hContexts hRaw
  have hCutStart : cut ≤ start := Nat.le_succ _
  have hCut : tr.take cut = past.take cut := by rw [← hTake,List.take_take,Nat.min_eq_left hCutStart]
  have hMon (q : Transcript) (hShared : q.take cut = past.take cut) (k : ℕ) (hk : k < N)
      (hAt : start+k < q.length) (hReply : (q[start+k]'hAt).2 = (tr[start+k]'(by omega)).2) :
      check (tup [V.view x tape q,unary k]) = [true] := by
    let i : Fin N := ⟨k,hk⟩
    have hC : cut ≤ q.length := by omega
    have hR : (q[start+k]'hAt).2 = List.ofFn (fourSharedReport (R.slots _).2 (raw i)) :=
      hReply.trans (hRaw i)
    rw [(hRoute lam C tape q k).2,if_pos (show k < protocolFourDistillationRounds lam C from hRound ▸ hk)]
    exact (R.check_iff hCB x tape q i (raw i) (hFit lam C).2.2 hAt hR (hContexts q hC hShared)).2 (hGood i)
  constructor
  · intro i row
    let q := earlier i.val
    have hPrefix : q.length = start+i.val := by
      change (tr.take (start+i.val)).length = _
      rw [List.length_take,Nat.min_eq_left (by omega)]
    have hCutQ : q.take cut = past.take cut := by
      change (tr.take (start+i.val)).take cut = _
      rw [List.take_take,Nat.min_eq_left (by omega),hCut]
    have hPass (j : ℕ) (hj : j < i.val) : check (tup [V.view x tape q,unary j]) = [true] := by
      have hAt : start+j < q.length := by omega
      apply hMon q hCutQ j (hj.trans i.isLt) hAt
      change (tr.take (start+i.val))[start+j].2 = _
      rw [List.getElem_take]
    have hI : i.val < protocolFourDistillationRounds lam C := hRound ▸ i.isLt
    have hTotal : i.val < protocolFourAndGadgetRounds lam C :=
      hI.trans_le (Nat.le_add_right _ _)
    apply hState.checkedPrefix_program hFit lam C tape q i.val row.circuit row.dataFits hPrefix hTotal
      (by rw [hCutQ]; exact hFront) hPass
    rw [(hRoute lam C tape q i.val).1 hI]
    exact R.send_eq hCB x tape q i (hContexts q (by omega) hCutQ) hBounds
  · intro t ht hNt q hLenQ hTakeQ
    have hCutQ : q.take cut = past.take cut := by
      rw [← hCut,← hTakeQ,List.take_take,Nat.min_eq_left (by omega)]
    have hPass (j : ℕ) (hj : j < t) : check (tup [V.view x tape q,unary j]) = [true] := by
      by_cases hSmall : j < N
      · have hAt : start+j < q.length := by omega
        apply hMon q hCutQ j hSmall hAt
        have hr := congrArg (fun h : Transcript => (h[start+j]?).map Prod.snd) hTakeQ
        rw [List.getElem?_take,List.getElem?_eq_getElem hAt,if_pos (by omega),
          List.getElem?_eq_getElem (by omega),Option.map_some,Option.map_some] at hr
        exact Option.some.inj hr
      · rw [(hRoute lam C tape q j).2,if_neg (show ¬ j < protocolFourDistillationRounds lam C from hRound ▸ hSmall)]
    have hEnd := hState.checkedPrefix lam C tape q t hLenQ ht (by rw [hCutQ]; exact hFront) hPass
    exact ⟨hEnd.2,hEnd.1⟩

end FourRosterReplay

end QSampVerif.HNTest.NativeMeasurement
