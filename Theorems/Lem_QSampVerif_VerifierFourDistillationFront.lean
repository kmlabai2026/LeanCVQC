import Theorems.Lem_QSampVerif_ProtocolFourDistillationCallbacks
import Theorems.Lem_QSampVerif_VerifierPreparationHandoff
import Theorems.Lem_QSampVerif_ProtocolFourDistillationHorizon

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval

private theorem stageVerdict_polytime {pass : Str → Str} (hPass : PolyTimeComputable pass) :
    PolyTimeComputable (fun w => encOpt (if (pass w).getD 0 false then some [] else none)) := by
  let step (s : Option Bool) (b : Bool) := s.or (some b)
  let out (s : Option Bool) := encOpt (if s.getD false then some [] else none)
  have h (s : Option Bool) (w : Str) : w.foldl step s = s.or w.head? := by
    induction w generalizing s with
    | nil => cases s <;> rfl
    | cons b bs ih => rw [List.foldl_cons,ih]; cases s <;> rfl
  have hSpec : (fun w : Str => out (w.foldl step none)) =
      fun w => encOpt (if w.getD 0 false then some [] else none) := by
    funext w
    rw [h]
    cases w <;> rfl
  exact (hSpec ▸ FiniteStateReadout.polytime step out none).comp hPass

/-- Append the original disclosure and monitor a fixed number of scheduled
rounds using the exact clipped view for each command and completed check. -/
theorem verifierPreparationMonitored_polytime {front : ClassicalVerifier} (hFront : front.IsPPT)
    {rounds : Str → ℕ} (hRounds : PolyTimeComputable (fun x => unary (rounds x)))
    {reveal send check : Str → Str} (hReveal : PolyTimeComputable reveal)
    (hSend : PolyTimeComputable send) (hCheck : PolyTimeComputable check) :
    ∃ (V : ClassicalVerifier) (pass : Str → Str),
      V.IsPPT ∧ PolyTimeComputable pass ∧ V.msgBound = front.msgBound ∧ V.coinLen = front.coinLen ∧
      (∀ x, V.rounds x = front.rounds x+1+rounds x) ∧
      (∀ (x tape : Str) (tr : List (Str × Str)),
        front.output (front.view x tape (tr.take (front.rounds x))) = none → V.output (V.view x tape tr) = none) ∧
      ∀ (x tape : Str) (tr : List (Str × Str)),
        let view := V.view x tape tr
        let root := front.rounds x+1
        let localRound := tr.length-root
        let completed := min localRound (rounds x)
        let accepted := (front.output (front.view x tape (tr.take (front.rounds x)))).isSome
        let passed := ((List.range completed).flatMap (fun i => check (tup [view,unary i]))).all id
        pass view = [passed] ∧
        V.next view = (if tr.length < front.rounds x then front.next (front.view x tape tr)
          else if accepted then
            if tr.length = front.rounds x then reveal (tup [x,tape])
            else if root ≤ tr.length ∧ localRound < rounds x ∧
              passed = true then send (tup [view,unary localRound])
            else []
          else []) ∧
        V.output view = if accepted && passed then some [] else none := by
  let first (x : Str) := front.rounds x+1
  have hOne : PolyTimeComputable (fun _ : Str => unary 1) := by
    let one := StringTransducers.rewriteBits (unary 1) [] (fun _ => [])
    have h : one = fun _ => unary 1 := by
      funext w
      simp [one,StringTransducers.rewriteBits,List.flatMap_eq_nil_iff]
    rw [← h]
    exact StringTransducers.rewriteBits_polytime ..
  have hFirst : PolyTimeComputable (fun x => unary (first x)) := by
    have hEq : (fun x => unary (first x)) = fun x => unary (front.rounds x) ++ unary 1 :=
      funext fun x => List.replicate_add (front.rounds x) 1 true
    rw [hEq]
    exact hFront.2.2.1.append hOne
  obtain ⟨next,pass,hNext,hPass,hMonitored⟩ := verifierMonitoredSuffix_polytime hFirst hRounds hSend hCheck
  let finish (w : Str) : Option Str := if (pass w).getD 0 false then some [] else none
  have hCoins : PolyTimeComputable (fun _ : Str => unary 0) := by
    let empty := StringTransducers.rewriteBits [] [] (fun _ => [])
    have h : empty = fun _ => unary 0 := by
      funext w
      simp [empty,StringTransducers.rewriteBits,List.flatMap_eq_nil_iff,unary]
    rw [← h]
    exact StringTransducers.rewriteBits_polytime ..
  obtain ⟨V,hV,hMsg,hRound,hReplay⟩ := verifierPreparationHandoff_polytime hFront hReveal hNext
    (stageVerdict_polytime hPass : PolyTimeComputable (fun w => encOpt (finish w))) hRounds hCoins
  refine ⟨V,pass,hV,hPass,hMsg,funext (fun x => by simpa only [Nat.add_zero] using (hRound x).2),
    fun x => (hRound x).1,?_,?_⟩
  · intro x tape tr hReject
    rw [(hReplay x tape tr).2,hReject]
    rfl
  intro x tape tr view root localRound completed accepted passed
  obtain ⟨hPass',hNext'⟩ := hMonitored V x tape tr
  obtain ⟨hn,ho⟩ := hReplay x tape tr
  refine ⟨hPass',?_,?_⟩
  · rw [hn,hNext']
  · rw [ho]
    change (if accepted then (if (pass view).getD 0 false then some [] else none) else none) = _
    rw [hPass']
    cases accepted <;> rfl

/-- Append real-copy disclosure followed by the four-ary distillation
stage. Its horizon is the public original roster count. Every completed
reply is replayed and the verifier stops issuing commands upon rejection. -/
theorem verifierFourDistillationFront_polytime {front : ClassicalVerifier} (hFront : front.IsPPT)
    {reveal context bounds command verify : Str → Str}
    (hReveal : PolyTimeComputable reveal) (hContext : PolyTimeComputable context)
    (hBounds : PolyTimeComputable bounds) (hCommand : PolyTimeComputable command)
    (hVerify : PolyTimeComputable verify) :
    ∃ (V : ClassicalVerifier) (send check pass : Str → Str),
      V.IsPPT ∧ PolyTimeComputable send ∧ PolyTimeComputable check ∧ PolyTimeComputable pass ∧
      V.msgBound = front.msgBound ∧ V.coinLen = front.coinLen ∧
      (∀ lam C, V.rounds (commonInput lam C) =
        front.rounds (commonInput lam C)+1+protocolFourDistillationRounds lam C) ∧
      (∀ lam C (tape : Str) (tr : List (Str × Str)) (accept : ℕ → Bool),
        let x := commonInput lam C
        let view := V.view x tape tr
        let root := front.rounds x+1
        let localRound := tr.length-root
        let completed := min localRound (protocolFourDistillationRounds lam C)
        let accepted := (front.output (front.view x tape (tr.take (front.rounds x)))).isSome
        (∀ i < completed, check (tup [view,unary i]) = [accept i]) →
        pass view = [((List.range completed).map accept).all id] ∧
        V.next view = (if tr.length < front.rounds x then front.next (front.view x tape tr)
          else if accepted then
            if tr.length = front.rounds x then reveal (tup [x,tape])
            else if root ≤ tr.length ∧ localRound < protocolFourDistillationRounds lam C ∧
              ((List.range completed).map accept).all id = true then send (tup [view,unary localRound])
            else []
          else []) ∧
        V.output view = if accepted && ((List.range completed).map accept).all id then some [] else none) ∧
      (∀ (W : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str))
        (round : ℕ) (hIndex : front.rounds x+1+round < tr.length),
        let view := W.view x tape tr
        check (tup [view,unary round]) =
          verify (tup [context view,unary round,(tr[front.rounds x+1+round]'hIndex).2.take (W.msgBound x)])) ∧
      ∀ (W : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (round depth v ambient gates reports : ℕ)
        (jobs : List PreparationTreeKind) (roster : List Str) (perm order : Str),
        let view := W.view x tape tr
        context view = tup [preparationJobsCode jobs,unary (4^depth),unary (7^v),tup roster,perm,order] →
        bounds x = tup [unary ambient,unary gates,unary reports] →
        send (tup [view,unary round]) =
          command (tup [preparationJobsCode jobs,unary (4^depth),unary round,unary (7^v),unary ambient,
            unary gates,unary reports,tup roster]) := by
  let first (x : Str) := front.rounds x+1
  have hOne : PolyTimeComputable (fun _ : Str => unary 1) := by
    let one := StringTransducers.rewriteBits (unary 1) [] (fun _ => [])
    have h : one = fun _ => unary 1 := by
      funext w
      have hEmpty : w.flatMap (fun _ => ([] : Str)) = [] := List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
      simp only [one,StringTransducers.rewriteBits,hEmpty,List.append_nil]
    rw [← h]
    exact StringTransducers.rewriteBits_polytime ..
  have hFirst : PolyTimeComputable (fun x => unary (first x)) := by
    have hEq : (fun x => unary (first x)) = fun x => unary (front.rounds x) ++ unary 1 :=
      funext fun x => List.replicate_add (front.rounds x) 1 true
    rw [hEq]
    exact hFront.2.2.1.append hOne
  obtain ⟨count,hCount,hc⟩ := protocolFourDistillationRounds_polytime
  let rounds (x : Str) := (count x).length
  have hRounds : PolyTimeComputable (fun x => unary (rounds x)) := unaryLength_polytime.comp hCount
  have hCount' (lam : ℕ) (C : TargetCircuit) :
      rounds (commonInput lam C) = protocolFourDistillationRounds lam C := by
    change (count (commonInput lam C)).length = _
    rw [hc]
    exact List.length_replicate
  obtain ⟨send,hSend,hs⟩ := fourDistillationSendFromView_polytime hContext hBounds hCommand
  obtain ⟨check,hCheck,hCheckAt⟩ := fourDistillationCheckFromView_polytime hContext hVerify hFirst
  obtain ⟨V,pass,hV,hPass,hMsg,hCoin,hRound,_,hReplay⟩ :=
    verifierPreparationMonitored_polytime hFront hRounds hReveal hSend hCheck
  refine ⟨V,send,check,pass,hV,hSend,hCheck,hPass,hMsg,hCoin,?_,?_,hCheckAt,hs⟩
  · intro lam C
    rw [hRound,hCount']
  · intro lam C tape tr accept x view root localRound completed accepted hAt
    have hBound : rounds x = protocolFourDistillationRounds lam C := hCount' lam C
    have hm := hReplay x tape tr
    dsimp only at hm
    rw [hBound] at hm
    have hWord := verifierCheckWords_eq completed (fun i => check (tup [view,unary i])) accept hAt
    change (List.range (min (tr.length-(front.rounds x+1)) (protocolFourDistillationRounds lam C))).flatMap
      (fun i => check (tup [V.view x tape tr,unary i])) = _ at hWord
    rw [hWord] at hm
    exact hm

end QSampVerif
