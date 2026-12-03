import Theorems.Lem_QSampVerif_VerifierPrefixView
import Theorems.Lem_QSampVerif_FiniteStateReadout

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private theorem verifierVerdictBit_polytime {finish : Str → Option Str}
    (hFinish : PolyTimeComputable (fun w => encOpt (finish w))) :
    PolyTimeComputable (fun w => unary (finish w).isSome.toNat) := by
  let keep (state : Option Bool) (b : Bool) := state.or (some b)
  have hFirst (s : Option Bool) (w : Str) : w.foldl keep s = s.or w.head? := by
    induction w generalizing s with
    | nil => cases s <;> rfl
    | cons a rest ih => rw [List.foldl_cons,ih]; cases s <;> rfl
  let count (w : Str) := unary ((w.foldl keep none).getD false).toNat
  have hCount : PolyTimeComputable count := FiniteStateReadout.polytime keep
    (fun s => unary (s.getD false).toNat) none
  have h : (fun w => count (encOpt (finish w))) = fun w => unary (finish w).isSome.toNat := by
    funext w
    change unary (((encOpt (finish w)).foldl keep none).getD false).toNat = _
    rw [hFirst]
    cases finish w <;> rfl
  exact h ▸ hCount.comp hFinish

private theorem verifierOptionalHandoff_polytime (disclose : Bool) {front : ClassicalVerifier} (hFront : front.IsPPT)
    {reveal next : Str → Str} {finish : Str → Option Str} {extraRounds extraCoins : Str → ℕ}
    (hReveal : PolyTimeComputable reveal) (hNext : PolyTimeComputable next)
    (hFinish : PolyTimeComputable (fun w => encOpt (finish w)))
    (hExtraRounds : PolyTimeComputable (fun x => unary (extraRounds x)))
    (hExtraCoins : PolyTimeComputable (fun x => unary (extraCoins x))) :
    ∃ V : ClassicalVerifier, V.IsPPT ∧ V.msgBound = front.msgBound ∧
      (∀ x, V.rounds x = front.rounds x+disclose.toNat+extraRounds x ∧ V.coinLen x = front.coinLen x+extraCoins x) ∧
      ∀ x tape tr,
        let view := V.view x tape tr
        let verdict := front.output (front.view x tape (tr.take (front.rounds x)))
        V.next view = (if tr.length < front.rounds x then front.next (front.view x tape tr)
          else if verdict.isSome then
            (if disclose = true ∧ tr.length = front.rounds x then reveal (tup [x,tape]) else next view) else []) ∧
        V.output view = if verdict.isSome then finish view else none := by
  obtain ⟨hFrontNext,hFrontFinish,hFrontRounds,hFrontCoins,hFrontCap,_⟩ := hFront
  obtain ⟨count,hCount,hc⟩ := verifierTranscriptLength_polytime
  obtain ⟨prefixView,hPrefix,hp⟩ := verifierPrefixView_polytime
  obtain ⟨pick,hPick,hk⟩ := unaryTupleLookup_polytime
  let boundary := if disclose then 2 else 3
  obtain ⟨phase,hPhase,hs⟩ := ifLt (argument (0 : Fin 3)) (argument 1) (constant 0)
    (ifLt (argument 2) (constant 1) (constant 1)
      (ifLt (argument 1) (argument 0) (constant 3) (constant boundary)))
  choose field hField hF using (fun i : Fin 3 => tupField_polytime i)
  let rounds (w : Str) := unary (front.rounds (field 0 w))
  have hRounds : PolyTimeComputable rounds := hFrontRounds.comp (hField 0)
  let trim (w : Str) := prefixView (tup [rounds w,w])
  let pass (w : Str) := (front.output (trim w)).isSome
  have hId : PolyTimeComputable (id : Str → Str) := by
    have h : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits]
    rw [← h]
    exact StringTransducers.rewriteBits_polytime ..
  have hTrim : PolyTimeComputable trim := hPrefix.comp (hRounds.tup2 hId)
  have hPass : PolyTimeComputable (fun w => unary (pass w).toNat) := (verifierVerdictBit_polytime hFrontFinish).comp hTrim
  let args (w : Str) := tup [count w,rounds w,unary (pass w).toNat]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [count,rounds,fun w => unary (pass w).toNat]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hCount
    · exact hRounds
    · exact hPass
  let expose (w : Str) := reveal (tup [field 0 w,field 1 w])
  have hExpose : PolyTimeComputable expose := hReveal.comp ((hField 0).tup2 (hField 1))
  let empty := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hEmpty : PolyTimeComputable empty := StringTransducers.rewriteBits_polytime ..
  have hEmptyEq (w : Str) : empty w = [] := by
    simp only [empty,StringTransducers.rewriteBits,List.nil_append,List.append_nil,List.flatMap_eq_nil_iff]
    exact fun _ _ => True.intro
  let choices (w : Str) := tup [front.next w,empty w,expose w,next w]
  have hChoices : PolyTimeComputable choices := by
    apply tuple_polytime [front.next,empty,expose,next]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hFrontNext
    · exact hEmpty
    · exact hExpose
    · exact hNext
  let send (w : Str) := pick (tup [phase (args w),choices w])
  have hSend : PolyTimeComputable send := hPick.comp ((hPhase.comp hArgs).tup2 hChoices)
  let reject := StringTransducers.rewriteBits (encOpt none) [] (fun _ => [])
  have hReject : PolyTimeComputable reject := StringTransducers.rewriteBits_polytime ..
  let out (w : Str) := if pass w then finish w else none
  have hOutEq (w : Str) : encOpt (out w) = pick (tup [unary (pass w).toNat,tup [reject w,encOpt (finish w)]]) := by
    have hRejectEq : reject w = encOpt none := by simp [reject,StringTransducers.rewriteBits]
    rw [hRejectEq]
    cases h : pass w
    · rw [show out w = none by simp [out,h]]
      exact (hk [encOpt none,encOpt (finish w)] 0 (by change 0 < 2; decide)).symm
    · rw [show out w = finish w by simp [out,h]]
      exact (hk [encOpt none,encOpt (finish w)] 1 (by change 1 < 2; decide)).symm
  have hOut : PolyTimeComputable (encOpt ∘ out) := by
    have hEncoded : (encOpt ∘ out) = fun w => pick (tup [unary (pass w).toNat,tup [reject w,encOpt (finish w)]]) := funext hOutEq
    rw [hEncoded]
    exact hPick.comp (hPass.tup2 (hReject.tup2 hFinish))
  let V : ClassicalVerifier :=
    { rounds := fun x => front.rounds x+disclose.toNat+extraRounds x
      coinLen := fun x => front.coinLen x+extraCoins x
      msgBound := front.msgBound
      next := send
      output := out }
  refine ⟨V,?_,rfl,fun _ => ⟨rfl,rfl⟩,?_⟩
  · have hAppend (a b : ℕ) : unary (a+b) = unary a ++ unary b := List.replicate_add _ _ _
    have hDisclosure : PolyTimeComputable (fun _ : Str => unary disclose.toNat) := by
      have h : StringTransducers.rewriteBits (unary disclose.toNat) [] (fun _ => []) = fun _ : Str => unary disclose.toNat := by
        funext w
        have he : w.flatMap (fun _ => ([] : Str)) = [] := List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
        simp only [StringTransducers.rewriteBits,he,List.append_nil]
      rw [← h]
      exact StringTransducers.rewriteBits_polytime ..
    have hNewRounds : PolyTimeComputable (fun x => unary (V.rounds x)) := by
      simpa only [V,hAppend] using (hFrontRounds.append hDisclosure).append hExtraRounds
    have hNewCoins : PolyTimeComputable (fun x => unary (V.coinLen x)) := by
      simpa only [V,hAppend] using hFrontCoins.append hExtraCoins
    obtain ⟨r,hr⟩ := hNewRounds.output_length_polynomial
    obtain ⟨c,hc'⟩ := hNewCoins.output_length_polynomial
    obtain ⟨m,hm⟩ := hFrontCap.output_length_polynomial
    refine ⟨hSend,hOut,hNewRounds,hNewCoins,hFrontCap,⟨r+c+m,fun x => ?_⟩⟩
    simp only [unary,List.length_replicate] at hr hc' hm
    rw [Polynomial.eval_add,Polynomial.eval_add]
    exact Nat.add_le_add (Nat.add_le_add (hr x) (hc' x)) (hm x)
  · intro x tape tr view verdict
    let old := front.view x tape tr
    have hView : view = old := rfl
    have h0 : field 0 view = x := by
      rw [hView]
      exact hF 0 ![x,tape,_]
    have h1 : field 1 view = tape := by
      rw [hView]
      exact hF 1 ![x,tape,_]
    have hRound : rounds view = unary (front.rounds x) := congrArg (fun x => unary (front.rounds x)) h0
    have hTrimEq : trim view = front.view x tape (tr.take (front.rounds x)) := by
      change prefixView (tup [rounds view,view]) = _
      rw [hRound,hView,hp]
    have hPassEq : pass view = verdict.isSome := congrArg (fun w => (front.output w).isSome) hTrimEq
    have hChoice : choices view = tup [front.next old,[],reveal (tup [x,tape]),next view] := by
      have hOldNext : front.next view = front.next old := congrArg front.next hView
      simp only [choices,expose,hOldNext,hEmptyEq,h0,h1]
    have hPhaseEq : phase (args view) = unary (if tr.length < front.rounds x then 0
        else if verdict.isSome then (if disclose = true ∧ tr.length = front.rounds x then 2 else 3) else 1) := by
      change phase (tup [count view,rounds view,unary (pass view).toNat]) = _
      rw [show count view = unary tr.length from hc V x tape tr,hRound,hPassEq]
      rw [show phase (tup [unary tr.length,unary (front.rounds x),unary verdict.isSome.toNat]) = _
        from hs ![tr.length,front.rounds x,verdict.isSome.toNat]]
      by_cases hBefore : tr.length < front.rounds x
      · simp [hBefore]
      · by_cases hEqual : tr.length = front.rounds x
        · cases disclose <;> cases verdict.isSome <;> simp [hEqual,boundary]
        · have hPast : front.rounds x < tr.length := by omega
          cases verdict.isSome <;> simp [hBefore,hEqual,hPast]
    refine ⟨?_,?_⟩
    · change pick (tup [phase (args view),choices view]) = _
      rw [hPhaseEq,hChoice]
      split
      · exact hk _ 0 (by change 0 < 4; decide)
      · split
        · split
          · exact hk _ 2 (by change 2 < 4; decide)
          · exact hk _ 3 (by change 3 < 4; decide)
        · exact hk _ 1 (by change 1 < 4; decide)
    · change (if pass view then finish view else none) = _
      rw [hPassEq]

/-- Append the real-copy reveal and an authenticated continuation to an
already implemented preparation verifier. The reveal is gated by the
verdict on the completed preparation prefix and uses its original tape. -/
theorem verifierPreparationHandoff_polytime {front : ClassicalVerifier} (hFront : front.IsPPT)
    {reveal next : Str → Str} {finish : Str → Option Str} {extraRounds extraCoins : Str → ℕ}
    (hReveal : PolyTimeComputable reveal) (hNext : PolyTimeComputable next)
    (hFinish : PolyTimeComputable (fun w => encOpt (finish w)))
    (hExtraRounds : PolyTimeComputable (fun x => unary (extraRounds x)))
    (hExtraCoins : PolyTimeComputable (fun x => unary (extraCoins x))) :
    ∃ V : ClassicalVerifier, V.IsPPT ∧ V.msgBound = front.msgBound ∧
      (∀ x, V.rounds x = front.rounds x+1+extraRounds x ∧ V.coinLen x = front.coinLen x+extraCoins x) ∧
      ∀ x tape tr,
        let view := V.view x tape tr
        let verdict := front.output (front.view x tape (tr.take (front.rounds x)))
        V.next view = (if tr.length < front.rounds x then front.next (front.view x tape tr)
          else if verdict.isSome then (if tr.length = front.rounds x then reveal (tup [x,tape]) else next view) else []) ∧
        V.output view = if verdict.isSome then finish view else none := by
  obtain ⟨V,hV,hMsg,hRounds,h⟩ := verifierOptionalHandoff_polytime true hFront hReveal hNext hFinish hExtraRounds hExtraCoins
  exact ⟨V,hV,hMsg,hRounds,fun x tape tr => by simpa only [true_and] using h x tape tr⟩

/-- Append authenticated rounds directly at the prefix boundary. Both
stages see the same original clipping and the same private tape. -/
theorem verifierAppendSuffix_polytime {front : ClassicalVerifier} (hFront : front.IsPPT)
    {next : Str → Str} {finish : Str → Option Str} {extraRounds : Str → ℕ}
    (hNext : PolyTimeComputable next) (hFinish : PolyTimeComputable (fun w => encOpt (finish w)))
    (hExtraRounds : PolyTimeComputable (fun x => unary (extraRounds x))) :
    ∃ V : ClassicalVerifier, V.IsPPT ∧ V.msgBound = front.msgBound ∧ V.coinLen = front.coinLen ∧
      (∀ x, V.rounds x = front.rounds x+extraRounds x) ∧
      ∀ x tape tr,
        let view := V.view x tape tr
        let verdict := front.output (front.view x tape (tr.take (front.rounds x)))
        V.next view = (if tr.length < front.rounds x then front.next (front.view x tape tr)
          else if verdict.isSome then next view else []) ∧
        V.output view = if verdict.isSome then finish view else none := by
  let empty := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hEmpty : PolyTimeComputable empty := StringTransducers.rewriteBits_polytime ..
  have hCoin : PolyTimeComputable (fun _ : Str => unary 0) := by
    have hEq : empty = fun _ => unary 0 := by funext w; simp [empty,StringTransducers.rewriteBits,unary]
    rw [← hEq]
    exact hEmpty
  obtain ⟨V,hV,hMsg,hRounds,h⟩ := verifierOptionalHandoff_polytime false hFront hEmpty hNext hFinish hExtraRounds hCoin
  refine ⟨V,hV,hMsg,funext (fun x => ?_),fun x => ?_,fun x tape tr => ?_⟩
  · simpa only [Bool.toNat_false,Nat.add_zero] using (hRounds x).2
  · simpa only [Bool.toNat_false,Nat.add_zero] using (hRounds x).1
  · simpa only [Bool.false_eq_true,false_and,if_false] using h x tape tr

end QSampVerif
