import Theorems.Lem_QSampVerif_ProtocolFourOriginalRosterReadPath
import Theorems.Lem_QSampVerif_NativeAdaptiveAcceptedCounterfactual

set_option autoImplicit false
set_option maxRecDepth 10200
set_option maxHeartbeats 2700000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript NativeProgramEncoding
open FourOriginalClearFrontier _root_.QSampVerif.NativeEvalProgram
open scoped Classical Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Cuts (jobs : List PreparationTreeKind) (d : ℕ) := (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    {front Vfy : ClassicalVerifier}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- An already recorded Four verdict depends only on that raw reply
and the original private book at every later transcript prefix. -/
theorem literalVerdicts_take (x : Str) (tr : Transcript) (k cut : ℕ)
    (hk : k < rounds jobs d) (hAt : front.rounds x+1+k < (tr.take cut).length) :
    R.literalVerdicts (front := front) (V := Vfy) x (tr.take cut) k =
      R.literalVerdicts (front := front) (V := Vfy) x tr k := by
  have hTake : (tr.take cut).length ≤ tr.length := by rw [List.length_take]; exact Nat.min_le_right _ _
  have hFull : front.rounds x+1+k < tr.length := hAt.trans_le hTake
  rw [literalVerdicts,dif_pos ⟨hk,hAt⟩,literalVerdicts,dif_pos ⟨hk,hFull⟩]
  simp only [List.getElem_take]

/-- The public Four policy sends the original program on the selected
physical leaves at each absolute clock. -/
noncomputable def originalRosterPublicNext (start : ℕ) (tr : Transcript) : Str :=
  if h : tr.length-start < rounds jobs d then
    evalProgram ambient gates reports (R.eval ⟨tr.length-start,h⟩) le_rfl
  else []

variable {π' : Equiv.Perm (Fin (3*7^v))} {tapes' keys' : List Str}
    (R' : FourRosterReplay v d bits base ambient sourceRounds gates reports π' jobs tapes' keys')

/-- At any complete accepted original Four prefix, the clipped literal
command agrees with the public controller on the same selected leaves. -/
theorem originalRosterPublicNext_eq {context bounds reveal send check fourSend fourCheck : Str → Str}
    (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front Vfy reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec Vfy send fourSend check fourCheck)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : Transcript) (r : Fin (rounds jobs d))
    (hSelection : (R.leaves r).selected = (R'.leaves r).selected)
    (hClock : rounds jobs d = protocolFourDistillationRounds lam C) :
    let x := commonInput lam C
    let cut := front.rounds x
    tr.length = cut+1+r.val →
    (front.output (front.view x tape (tr.take cut))).isSome = true →
    context (Vfy.view x tape tr) = contextWord v d bits base sourceRounds π jobs tapes keys →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    sharedEvalInputSize ambient gates reports ≤ Vfy.msgBound x →
    (∀ i : Fin r.val, R.literalVerdicts (front := front) (V := Vfy) x tr i.val = true) →
    (Vfy.next (Vfy.view x tape tr)).take (Vfy.msgBound x) = R'.originalRosterPublicNext (cut+1) tr := by
  intro x cut hLength hFront hContext hBounds hCap hPass
  have hRound : r.val < protocolFourDistillationRounds lam C := hClock ▸ r.isLt
  have hTotal : r.val < protocolFourAndGadgetRounds lam C := hRound.trans_le (Nat.le_add_right _ _)
  have hNext := (R.literalPrefix_original hCB hState hRoute lam C tape tr r.val hLength hTotal.le hClock hFront hContext).2
  change Vfy.next (Vfy.view x tape tr) =
    (if r.val < protocolFourAndGadgetRounds lam C ∧ (∀ i : Fin r.val,
      R.literalVerdicts (front := front) (V := Vfy) x tr i.val = true)
      then send (tup [Vfy.view x tape tr,unary r.val]) else []) at hNext
  rw [hNext,if_pos ⟨hTotal,hPass⟩,(hRoute lam C tape tr r.val).1 hRound,R.send_eq hCB x tape tr r hContext hBounds]
  unfold originalRosterPublicNext
  simp only [hLength,Nat.add_sub_cancel_left,dif_pos r.isLt,Fin.eta]
  let word (E : {E : EvalCircuit // E.N ≤ ambient}) := evalProgram ambient gates reports E.val E.property
  have hProgram := congrArg word
    (Subtype.ext (R.eval_of_publicSelection R' r hSelection) :
      (⟨R.eval r,le_rfl⟩ : {E : EvalCircuit // E.N ≤ ambient}) = ⟨R'.eval r,le_rfl⟩)
  exact (List.take_of_length_le ((evalProgram_inputLength ambient gates reports (R.eval r) le_rfl).le.trans hCap)).trans hProgram

/-- Once the disclosed selected geometry is fixed, the guarded native
Four density can use a single public command policy for all original
private leaf key tables, including histories with short replies. -/
theorem originalRosterReadPath_apply_public {A : Type*} [AddCommMonoid A] [Module ℂ A]
    {context bounds reveal send check fourSend fourCheck : Str → Str}
    (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front Vfy reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec Vfy send fourSend check fourCheck)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (initial : Transcript) (P : Prover) (hAmbient : P.n = ambient)
    (a : Path P (front.rounds (commonInput lam C)+1) (Cuts jobs d))
    (V : ∀ j : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v j)))
    (hCSS : ∀ (j : FourJobs jobs) (y : Fin 3 → Word (originalRosterWidth jobs v j)),
      let u := originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[u] (R.originalJobSecret u) (PreparationTreeKind.reportPerm v π) y ↔
        supportedCSSReport (V j) y)
    (hSelection : ∀ r : Fin (rounds jobs d), (R.leaves r).selected = (R'.leaves r).selected)
    (hClock : rounds jobs d = protocolFourDistillationRounds lam C) (ψ : QState P.n)
    (actual : Transcript → Str)
    (readout : Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] A) :
    let x := commonInput lam C
    let cut := front.rounds x
    let start := cut+1
    let N := Cuts jobs d
    let fixedNext := R'.originalRosterPublicNext start
    let Q := originalRosterReadPath P fixedNext start (Vfy.msgBound x) initial a V
    let t := adaptiveResourceHistory P actual start N a initial
    let K := adaptivePathKraus P actual start N a initial
    initial.length = start →
    (front.output (front.view x tape (initial.take cut))).isSome = true →
    (∀ tr, tr.take start = initial →
      context (Vfy.view x tape tr) = contextWord v d bits base sourceRounds π jobs tapes keys) →
    (∀ tr, start ≤ tr.length → tr.length < start+N →
      actual tr = (Vfy.next (Vfy.view x tape tr)).take (Vfy.msgBound x)) →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    sharedEvalInputSize ambient gates reports ≤ Vfy.msgBound x →
    readout (adaptiveResourceHistory P fixedNext start N a initial)
      (nativePacketPhysicalSuffix (fun k => 3*fourOriginalRosterWidth d (originalRosterWidth jobs v) k)
      Q.step Q.msg Q.raw Q.select Q.accept 0 N
      (fourOriginalRosterMeasuredEquiv (originalRosterWidth jobs v) R.originalRosterKeyTape.2) (amplitudeDensity ψ)) =
      readout t (if ∀ i : Fin N, R.literalVerdicts (front := front) (V := Vfy) x t i.val = true
        then amplitudeDensity (K *ᵥ ψ) else 0) := by
  subst ambient
  intro x cut start N fixedNext Q t K hInitial hFront hContext hActual hBounds hCap
  rw [R.originalRosterReadPath_density P fixedNext x initial a V hCSS hInitial ψ]
  let accept (tr : Transcript) := ∀ i : Fin N, R.literalVerdicts (front := front) (V := Vfy) x tr i.val = true
  have hAgree (next : Transcript → Str) :
      let full := (adaptivePath P next start N a initial ψ).1
      accept full → ∀ j < N, actual (full.take (initial.length+j)) = fixedNext (full.take (initial.length+j)) := by
    intro full hPass j hj
    have hFull : full = adaptiveResourceHistory P next start N a initial :=
      congrArg Prod.fst (adaptivePath_eq_replay P next start N a initial ψ)
    have hLen : full.length = start+N := by rw [hFull,adaptiveResourceHistory_length,hInitial]
    have hjRound : j < rounds jobs d := by rw [originalRosterCount]; exact hj
    let r : Fin (rounds jobs d) := ⟨j,hjRound⟩
    let tr := full.take (initial.length+j)
    have hTrLen : tr.length = start+r.val :=
      (List.length_take_of_le (by rw [hLen,hInitial]; exact Nat.add_le_add_left hj.le _)).trans
        (congrArg (· + j) hInitial)
    have hPrefix : tr.take start = initial := by
      unfold tr
      rw [List.take_take,Nat.min_eq_left (by rw [hInitial]; exact Nat.le_add_right _ _),hFull]
      let row := initial ++ (adaptiveRecords P next start N a initial).map Prod.snd
      exact (congrArg (fun k => row.take k) hInitial.symm).trans List.take_append_length
    have hTrFront : tr.take cut = initial.take cut := by
      have hTake : (tr.take start).take cut = tr.take cut := by
        rw [List.take_take,Nat.min_eq_left (Nat.le_succ cut)]
      exact hTake.symm.trans (congrArg (List.take cut) hPrefix)
    change actual tr = fixedNext tr
    rw [hActual tr (by rw [hTrLen]; exact Nat.le_add_right _ _)
      (by rw [hTrLen]; exact Nat.add_lt_add_left hj _)]
    apply R.originalRosterPublicNext_eq R' hCB hState hRoute lam C tape tr r (hSelection r) hClock
      hTrLen (by rwa [hTrFront]) (hContext tr hPrefix) hBounds hCap
    intro i
    have hAt : front.rounds x+1+i.val < tr.length := by rw [hTrLen]; exact Nat.add_lt_add_left i.isLt _
    have his := hPass ⟨i.val,i.isLt.trans hj⟩
    rw [R.literalVerdicts_take x full i.val (initial.length+j) (i.isLt.trans hjRound) hAt]
    exact his
  have hPath := adaptivePath_accepted_eq_of_prefixCommand P fixedNext actual start N a initial ψ accept
    (fun row => readout row.1 (amplitudeDensity row.2))
    (fun h j hj => (hAgree fixedNext h j hj).symm) (fun h j hj => (hAgree actual h j hj).symm)
  simp only [adaptivePath_eq_replay] at hPath
  change (if accept (adaptiveResourceHistory P fixedNext start N a initial)
    then readout (adaptiveResourceHistory P fixedNext start N a initial)
      (amplitudeDensity ((adaptiveRecords P fixedNext start N a initial).foldl replayRecord ψ)) else 0) =
    (if accept t then readout t (amplitudeDensity ((adaptiveRecords P actual start N a initial).foldl replayRecord ψ)) else 0) at hPath
  have hStateEq (next : Transcript → Str) :
      adaptivePathKraus P next start N a initial *ᵥ ψ =
        (adaptiveRecords P next start N a initial).foldl replayRecord ψ :=
    (adaptivePathKraus_apply P next start N a initial ψ).trans
      (congrArg Prod.snd (adaptivePath_eq_replay P next start N a initial ψ))
  change readout (adaptiveResourceHistory P fixedNext start N a initial)
    (if accept (adaptiveResourceHistory P fixedNext start N a initial)
      then amplitudeDensity (adaptivePathKraus P fixedNext start N a initial *ᵥ ψ) else 0) =
    readout t (if accept t then amplitudeDensity (adaptivePathKraus P actual start N a initial *ᵥ ψ) else 0)
  rw [hStateEq fixedNext,hStateEq actual]
  simpa only [apply_ite,map_zero] using hPath

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
