import Theorems.Lem_QSampVerif_ProtocolFourMaliciousRaw
import Theorems.Lem_QSampVerif_ProtocolFourOriginalPath
import Theorems.Lem_QSampVerif_ProtocolFourPublicGeometry

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 8600

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeProgramEncoding
open Distillation TrapCode NativeFixedTranscript _root_.QSampVerif.NativeEvalProgram
open scoped Classical

/-- The actual post-disclosure controller accepts exactly the completed
literal Boolean checks and sends the next original command on acceptance. -/
theorem ProtocolFourStageState.literalPrefix {front V : ClassicalVerifier} {reveal send check : Str → Str}
    (h : ProtocolFourStageState front V reveal send check) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (tr : Transcript) (k : ℕ) (accept : ℕ → Bool) :
    let x := commonInput lam C
    let cut := front.rounds x
    let total := protocolFourAndGadgetRounds lam C
    tr.length = cut+1+k → k ≤ total →
    (front.output (front.view x tape (tr.take cut))).isSome = true →
    (∀ j < k, check (tup [V.view x tape tr,unary j]) = [accept j]) →
    (V.output (V.view x tape tr) = some [] ↔ ∀ i : Fin k, accept i.val = true) ∧
      (V.next (V.view x tape tr) =
        if k < total ∧ (∀ i : Fin k, accept i.val = true) then send (tup [V.view x tape tr,unary k]) else []) := by
  intro x cut total hLen hTotal hFront hCheck
  have hLocal : tr.length-(front.rounds x+1) = k := by
    change tr.length-(cut+1) = _
    omega
  have hLe : front.rounds x+1 ≤ tr.length := by change cut+1 ≤ _; omega
  have hLt : ¬ tr.length < front.rounds x := by change ¬ _ < cut; omega
  have hNe : ¬ tr.length = front.rounds x := by change ¬ _ = cut; omega
  have hChecks (i : ℕ) (hi : i < min (tr.length-(front.rounds x+1)) total) :
      check (tup [V.view x tape tr,unary i]) = [accept i] := hCheck i (by rwa [hLocal,Nat.min_eq_left hTotal] at hi)
  have hState := h lam C tape tr accept hChecks
  change V.next (V.view x tape tr) = _ ∧ V.output (V.view x tape tr) = _ at hState
  have hAll : ((List.range k).map accept).all id = true ↔ ∀ i : Fin k, accept i.val = true := by
    rw [List.all_eq_true]
    constructor
    · intro h i
      exact h (accept i.val) (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩)
    · intro h a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      exact h ⟨i,List.mem_range.mp hi⟩
  dsimp only [x,total,cut] at hLen hTotal hFront hLocal hLe hLt hNe hCheck hState ⊢
  simp only [hLt,hNe,hLe,hFront,hLocal,Nat.min_eq_left hTotal,if_false,if_true,Bool.true_and,true_and] at hState
  constructor
  · rw [hState.2]
    constructor
    · intro hs
      by_contra hg
      rw [if_neg (fun t => hg (hAll.mp t))] at hs
      contradiction
    · intro hg
      rw [if_pos (hAll.mpr hg)]
  · rw [hState.1]
    exact if_congr (and_congr_right (fun _ => hAll)) rfl rfl

namespace FourRosterReplay

private theorem evalProgram_congr {n g r : ℕ} {A B : EvalCircuit} (h : A = B)
    (hA : A.N ≤ n) (hB : B.N ≤ n) : evalProgram n g r A hA = evalProgram n g r B hB := by
  subst B
  rfl

/-- Controller verdict on an arbitrary complete original raw prefix.
Decoration rounds have no extra Four check. -/
noncomputable def literalVerdicts {front V : ClassicalVerifier}
    {v depth bits base ambient sourceRounds gates reports : ℕ} {π : Equiv.Perm (Fin (3*7^v))}
    {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)
    (x : Str) (tr : Transcript) (i : ℕ) : Bool :=
  if hi : i < rounds jobs depth ∧ front.rounds x+1+i < tr.length then
    let r : Fin (rounds jobs depth) := ⟨i,hi.1⟩
    let clipped := (tr[front.rounds x+1+i]'hi.2).2.take (V.msgBound x)
    let n := jobs[job r].resourceRows v
    let raw := (distillationRawEquiv n).symm (fun j => clipped.getD j.val false)
    decide (3*n ≤ clipped.length ∧ R.ValidReport r raw)
  else true

/-- The original literal verifier's Four prefix and output use exactly
the native raw width and CSS checks. This applies to all actual
transcripts, including synthetic prefixes used to compare secret tapes. -/
theorem literalPrefix_original {front V : ClassicalVerifier} {context bounds reveal send check fourSend fourCheck : Str → Str}
    {v depth bits base ambient sourceRounds gates reports : ℕ} {π : Equiv.Perm (Fin (3*7^v))}
    {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)
    (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front V reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec V send fourSend check fourCheck)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : Transcript) (k : ℕ) :
    let x := commonInput lam C
    let cut := front.rounds x
    let total := protocolFourAndGadgetRounds lam C
    let accept := R.literalVerdicts (front := front) (V := V) x tr
    tr.length = cut+1+k → k ≤ total →
    rounds jobs depth = protocolFourDistillationRounds lam C →
    (front.output (front.view x tape (tr.take cut))).isSome = true →
    context (V.view x tape tr) = contextWord v depth bits base sourceRounds π jobs tapes keys →
    (V.output (V.view x tape tr) = some [] ↔ ∀ i : Fin k, accept i.val = true) ∧
      (V.next (V.view x tape tr) =
        if k < total ∧ (∀ i : Fin k, accept i.val = true) then send (tup [V.view x tape tr,unary k]) else []) := by
  intro x cut total accept hLen hTotal hClock hFront hContext
  apply hState.literalPrefix lam C tape tr k accept hLen hTotal hFront
  intro j hj
  change check (tup [V.view x tape tr,unary j]) = _
  rw [(hRoute lam C tape tr j).2]
  by_cases hRound : j < rounds jobs depth
  · have hAt : front.rounds x+1+j < tr.length := by change cut+1+j < _; omega
    let r : Fin (rounds jobs depth) := ⟨j,hRound⟩
    rw [if_pos (hClock ▸ hRound),show accept j = _ from dif_pos ⟨hRound,hAt⟩]
    exact R.check_originalRaw_bit hCB x tape tr r hAt hContext
  · have hNo : ¬ j < protocolFourDistillationRounds lam C := hClock ▸ hRound
    have hFalse : ¬ (j < rounds jobs depth ∧ front.rounds x+1+j < tr.length) := fun h => hRound h.1
    rw [if_neg hNo,show accept j = true from dif_neg hFalse]

/-- Within one disclosed copy roster, a literal accepted prefix sends
the same physical Four instruction as a reference private tape. The
conclusion keeps the original message cap and exact absolute clock. -/
theorem literalNext_of_publicSelection {front V : ClassicalVerifier}
    {context bounds reveal send check fourSend fourCheck : Str → Str} {Pprep : ℕ → TargetCircuit → Prover}
    {v depth bits base sourceRounds : ℕ} {π π' : Equiv.Perm (Fin (3*7^v))}
    {jobs : List PreparationTreeKind} {tapes keys tapes' keys' : List Str}
    (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front V reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec V send fourSend check fourCheck)
    (hFit : ProtocolSharedEvalFits V Pprep) (lam : ℕ) (C : TargetCircuit)
    (R : FourRosterReplay v depth bits base (Pprep lam C).n sourceRounds
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π jobs tapes keys)
    (R' : FourRosterReplay v depth bits base (Pprep lam C).n sourceRounds
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π' jobs tapes' keys')
    (tape : Str) (tr : Transcript) (r : Fin (rounds jobs depth))
    (hSelection : (R.leaves r).selected = (R'.leaves r).selected)
    (hClock : rounds jobs depth = protocolFourDistillationRounds lam C) :
    let x := commonInput lam C
    let cut := front.rounds x
    tr.length = cut+1+r.val →
    (front.output (front.view x tape (tr.take cut))).isSome = true →
    context (V.view x tape tr) = contextWord v depth bits base sourceRounds π jobs tapes keys →
    bounds x = tup [unary (Pprep lam C).n,unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)] →
    (∀ i : Fin r.val, R.literalVerdicts (front := front) (V := V) x tr i.val = true) →
    (V.next (V.view x tape tr)).take (V.msgBound x) =
      evalProgram (Pprep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) (R'.eval r) le_rfl := by
  intro x cut hLen hFront hContext hBounds hPass
  have hRound : r.val < protocolFourDistillationRounds lam C := hClock ▸ r.isLt
  have hTotal : r.val < protocolFourAndGadgetRounds lam C := hRound.trans_le (Nat.le_add_right _ _)
  have h := R.literalPrefix_original hCB hState hRoute lam C tape tr r.val hLen hTotal.le hClock hFront hContext
  have hNext := h.2
  change V.next (V.view x tape tr) =
    (if r.val < protocolFourAndGadgetRounds lam C ∧ (∀ i : Fin r.val,
      R.literalVerdicts (front := front) (V := V) x tr i.val = true)
      then send (tup [V.view x tape tr,unary r.val]) else []) at hNext
  rw [hNext,if_pos ⟨hTotal,hPass⟩,(hRoute lam C tape tr r.val).1 hRound,R.send_eq hCB x tape tr r hContext hBounds]
  exact (hFit.takeProgram lam C (R.eval r) le_rfl).trans
    (evalProgram_congr (R.eval_of_publicSelection R' r hSelection) le_rfl le_rfl)

end FourRosterReplay
end QSampVerif.HNTest.NativeMeasurement
