import Theorems.Lem_QSampVerif_ProtocolFourOriginalRosterPublicPath

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10100
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open scoped Classical

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    {front beforeCCZ V : ClassicalVerifier}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

include R in
/-- A literal post-disclosure prefix with the original roster context
can emit only the empty success word. -/
theorem literalPrefix_output_of_isSome {context bounds reveal send check fourSend fourCheck : Str → Str}
    (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front beforeCCZ reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec beforeCCZ send fourSend check fourCheck)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : Transcript)
    (hClock : rounds jobs d = protocolFourDistillationRounds lam C) :
    let x := commonInput lam C
    context (beforeCCZ.view x tape tr) = contextWord v d bits base sourceRounds π jobs tapes keys →
    (beforeCCZ.output (beforeCCZ.view x tape tr)).isSome = true →
    beforeCCZ.output (beforeCCZ.view x tape tr) = some [] := by
  intro x hContext hOut
  let cut := front.rounds x
  let total := protocolFourAndGadgetRounds lam C
  let accept := R.literalVerdicts (front := front) (V := beforeCCZ) x tr
  have hCheck (j : ℕ) (hj : j < min (tr.length-(cut+1)) total) :
      check (tup [beforeCCZ.view x tape tr,unary j]) = [accept j] := by
    rw [(hRoute lam C tape tr j).2]
    by_cases hRound : j < rounds jobs d
    · have hAt : front.rounds x+1+j < tr.length := by
        have hj' := hj.trans_le (Nat.min_le_left _ _)
        change cut+1+j < _
        omega
      let r : Fin (rounds jobs d) := ⟨j,hRound⟩
      rw [if_pos (hClock ▸ hRound),show accept j = _ from dif_pos ⟨hRound,hAt⟩]
      exact R.check_originalRaw_bit hCB x tape tr r hAt hContext
    · have hNo : ¬j < protocolFourDistillationRounds lam C := hClock ▸ hRound
      rw [if_neg hNo,show accept j = true from dif_neg (fun h => hRound h.1)]
  have H := (hState lam C tape tr accept hCheck).2
  change beforeCCZ.output (beforeCCZ.view x tape tr) = _ at H
  rw [H] at hOut ⊢
  split at hOut
  · rename_i hPass
    exact if_pos hPass
  · contradiction

/-- A rejected raw Four record remains rejected through the actual
decorations and every later accepted-output continuation. -/
theorem literalFourReject_noExtension {O : Type*}
    {context bounds reveal send check fourSend fourCheck : Str → Str}
    (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front beforeCCZ reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec beforeCCZ send fourSend check fourCheck)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : Transcript) (decode : Str → Option O)
    (hClock : rounds jobs d = protocolFourDistillationRounds lam C) :
    let x := commonInput lam C
    let cut := front.rounds x
    let endFour := cut+1+rounds jobs d
    let endDecoration := beforeCCZ.rounds x
    let total := protocolFourAndGadgetRounds lam C
    endDecoration = cut+1+total → tr.length = endFour →
    (front.output (front.view x tape (tr.take cut))).isSome = true →
    beforeCCZ.msgBound x = V.msgBound x →
    (∀ τ, tr <+: τ →
      context (beforeCCZ.view x tape τ) = contextWord v d bits base sourceRounds π jobs tapes keys) →
    (∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (beforeCCZ.output (beforeCCZ.view x tape (τ.take endDecoration))).isSome = true) →
    (¬∀ r : Fin (rounds jobs d), R.literalVerdicts (front := front) (V := V) x tr r.val = true) →
    ∀ τ, tr <+: τ → (V.output (V.view x tape τ)).bind decode = none := by
  intro x cut endFour endDecoration total hDecoration hLen hFront hCap hContext hV hReject τ hPrefix
  cases hOutput : V.output (V.view x tape τ) with
  | none => rfl
  | some y =>
    have hAccepted := hV τ (by rw [hOutput]; rfl)
    let u := τ.take endDecoration
    let k := u.length-(cut+1)
    have hFourTotal : rounds jobs d ≤ total := by
      rw [hClock]
      exact Nat.le_add_right _ _
    have hTakeTr : u.take tr.length = tr := by
      obtain ⟨tail,rfl⟩ := hPrefix
      change ((tr++tail).take endDecoration).take tr.length = tr
      rw [List.take_take,Nat.min_eq_left (by rw [hLen,hDecoration]; exact Nat.add_le_add_left hFourTotal _),
        List.take_append_length]
    have hPref : tr <+: u := by rw [← hTakeTr]; exact List.take_prefix _ _
    have hStart : cut+1 ≤ u.length := by have h := hPref.length_le; rw [hLen] at h; omega
    have hkLen : u.length = cut+1+k := (Nat.add_sub_of_le hStart).symm
    have hk : k ≤ total := by
      have h := List.length_take_le endDecoration τ
      change u.length ≤ endDecoration at h
      rw [hDecoration] at h
      unfold k
      omega
    have hFrontU : (front.output (front.view x tape (u.take cut))).isSome = true := by
      have hTakeFront : (u.take tr.length).take cut = u.take cut := by
        rw [List.take_take,Nat.min_eq_left (by rw [hLen]; unfold endFour; omega)]
      rw [← hTakeFront,hTakeTr]
      exact hFront
    have hContextU := hContext u hPref
    have hGood := R.literalPrefix_output_of_isSome hCB hState hRoute lam C tape u hClock hContextU hAccepted
    have hAll := (R.literalPrefix_original hCB hState hRoute lam C tape u k hkLen hk hClock hFrontU hContextU).1.mp hGood
    exfalso
    apply hReject
    intro r
    have hLocal : r.val < k := by
      have hu := hPref.length_le
      rw [hLen,hkLen] at hu
      change cut+1+rounds jobs d ≤ cut+1+k at hu
      exact r.isLt.trans_le (Nat.le_of_add_le_add_left hu)
    have hAt : front.rounds x+1+r.val < (u.take tr.length).length := by
      rw [hTakeTr,hLen]
      exact Nat.add_lt_add_left r.isLt (cut+1)
    have h := hAll ⟨r.val,hLocal⟩
    rw [← R.literalVerdicts_take (Vfy := beforeCCZ) x u r.val tr.length r.isLt hAt,hTakeTr] at h
    simpa only [literalVerdicts,hCap] using h

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
