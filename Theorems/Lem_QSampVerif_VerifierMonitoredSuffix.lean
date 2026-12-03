import Theorems.Lem_QSampVerif_VerifierClippedReply
import Theorems.Lem_QSampVerif_NativeTemplateStream
import Theorems.Lem_QSampVerif_FiniteStateReadout

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private theorem acceptedReplyList_polytime : PolyTimeComputable (fun w : Str => [w.all id]) := by
  have h (w : Str) (a : Bool) : w.foldl Bool.and a = (a && w.all id) := by
    induction w generalizing a with
    | nil => simp
    | cons b bs ih => simp [ih,Bool.and_assoc]
  have he : (fun w : Str => [w.foldl Bool.and true]) = fun w => [w.all id] := by
    funext w
    simp [h]
  exact he ▸ FiniteStateReadout.polytime Bool.and (fun b => [b]) true

private theorem oneBitIndex_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ b : Bool, f [b] = unary b.toNat := by
  obtain ⟨f,hf,h⟩ := FiniteStateReadout.bounded_polytime 1 (fun w => unary (w.getD 0 false).toNat)
  refine ⟨f,hf,fun b => ?_⟩
  rw [h _ (by simp)]
  rfl

/-- Replay the completed rounds of a prescribed verifier suffix. A failed
check blocks later commands. A command uses only the original clipped
view and the local round index. -/
theorem verifierMonitoredSuffix_polytime
    {start rounds : Str → ℕ} (hStart : PolyTimeComputable (fun x => unary (start x)))
    (hRounds : PolyTimeComputable (fun x => unary (rounds x)))
    {command check : Str → Str} (hCommand : PolyTimeComputable command) (hCheck : PolyTimeComputable check) :
    ∃ send pass : Str → Str, PolyTimeComputable send ∧ PolyTimeComputable pass ∧
      ∀ (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (accept : ℕ → Bool),
        let view := V.view x tape tr
        let localRound := tr.length-start x
        let completed := min localRound (rounds x)
        (∀ i < completed, check (tup [view,unary i]) = [accept i]) →
        pass view = [((List.range completed).map accept).all id] ∧
        send view = (if start x ≤ tr.length ∧ localRound < rounds x ∧
          ((List.range completed).map accept).all id = true then
            command (tup [view,unary localRound]) else []) := by
  obtain ⟨count,hCount,hc⟩ := verifierTranscriptLength_polytime
  obtain ⟨loop,hLoop,hl⟩ := NativeTemplateStream.indexedRows_polytime hCheck
  obtain ⟨pick,hPick,hp⟩ := unaryTupleLookup_polytime
  obtain ⟨asIndex,hAsIndex,hi⟩ := oneBitIndex_polytime
  obtain ⟨subtract,hSubtract,hd⟩ := sub (argument (0 : Fin 2)) (argument 1)
  obtain ⟨minimum,hMinimum,hm⟩ := ifLt (argument (0 : Fin 2)) (argument 1) (argument 0) (argument 1)
  obtain ⟨allowed,hAllowed,ha⟩ := ifLt (argument (0 : Fin 5)) (argument 1) (constant 0)
    (ifLt (argument 2) (argument 3) (argument 4) (constant 0))
  obtain ⟨common,hCommon,hc0⟩ := tupField_polytime (0 : Fin 3)
  let identity := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdentity : PolyTimeComputable identity := StringTransducers.rewriteBits_polytime ..
  let empty := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hEmpty : PolyTimeComputable empty := StringTransducers.rewriteBits_polytime ..
  let first (w : Str) := unary (start (common w))
  let used (w : Str) := unary (rounds (common w))
  have hFirst : PolyTimeComputable first := hStart.comp hCommon
  have hUsed : PolyTimeComputable used := hRounds.comp hCommon
  let pos (w : Str) := subtract (tup [count w,first w])
  have hPos : PolyTimeComputable pos := hSubtract.comp (hCount.tup2 hFirst)
  let seen (w : Str) := minimum (tup [pos w,used w])
  have hSeen : PolyTimeComputable seen := hMinimum.comp (hPos.tup2 hUsed)
  let checkPrefix (w : Str) := [(loop (tup [identity w,seen w])).all id]
  have hCheckPrefix : PolyTimeComputable checkPrefix :=
    acceptedReplyList_polytime.comp (hLoop.comp (hIdentity.tup2 hSeen))
  let enabled (w : Str) := allowed (tup [count w,first w,pos w,used w,asIndex (checkPrefix w)])
  have hEnabled : PolyTimeComputable enabled := by
    apply hAllowed.comp
    apply tuple_polytime [count,first,pos,used,asIndex ∘ checkPrefix]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hCount
    · exact hFirst
    · exact hPos
    · exact hUsed
    · exact hAsIndex.comp hCheckPrefix
  let cmd (w : Str) := command (tup [identity w,pos w])
  have hCmd : PolyTimeComputable cmd := hCommand.comp (hIdentity.tup2 hPos)
  let send (w : Str) := pick (tup [enabled w,tup [empty w,cmd w]])
  have hSend : PolyTimeComputable send := hPick.comp (hEnabled.tup2 (hEmpty.tup2 hCmd))
  refine ⟨send,checkPrefix,hSend,hCheckPrefix,?_⟩
  intro V x tape tr accept view localRound completed hCheckAt
  let trans := tup (tr.flatMap fun row => [row.1.take (V.msgBound x),row.2.take (V.msgBound x)])
  have hX : common view = x := hc0 ![x,tape,trans]
  have hCount' : count view = unary tr.length := hc V x tape tr
  have hFirst' : first view = unary (start x) := congrArg (fun t => unary (start t)) hX
  have hUsed' : used view = unary (rounds x) := congrArg (fun t => unary (rounds t)) hX
  have hId : identity view = view := by simp [identity,StringTransducers.rewriteBits]
  have hPos' : pos view = unary localRound := by
    change subtract (tup [count view,first view]) = _
    rw [hCount',hFirst']
    exact hd ![tr.length,start x]
  have hSeen' : seen view = unary completed := by
    change minimum (tup [pos view,used view]) = _
    rw [hPos',hUsed']
    change minimum (input (![localRound,rounds x] : Fin 2 → ℕ)) = _
    have he := hm ![localRound,rounds x]
    change _ = unary (if localRound < rounds x then localRound else rounds x) at he
    rw [he]
    by_cases hh : localRound < rounds x
    · rw [if_pos hh,show completed = localRound from Nat.min_eq_left hh.le]
    · rw [if_neg hh,show completed = rounds x from Nat.min_eq_right (Nat.le_of_not_gt hh)]
  have hPrefix' : checkPrefix view = [((List.range completed).map accept).all id] := by
    change [(loop (tup [identity view,seen view])).all id] = _
    rw [hId,hSeen',hl,List.flatMap_congr (fun i hi => hCheckAt i (List.mem_range.mp hi))]
    simpa only [List.flatMap_map,Function.comp_def] using congrArg (fun w : Str => [w.all id])
      (List.flatMap_singleton' ((List.range completed).map accept))
  let pass := ((List.range completed).map accept).all id
  have hValid : enabled view = unary (if tr.length < start x then 0 else if localRound < rounds x then pass.toNat else 0) := by
    change allowed (tup [count view,first view,pos view,used view,asIndex (checkPrefix view)]) = _
    rw [hCount',hFirst',hPos',hUsed',hPrefix',hi]
    exact ha ![tr.length,start x,localRound,rounds x,pass.toNat]
  have hEmpty' : empty view = [] := by
    have he : view.flatMap (fun _ => ([] : Str)) = [] := List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
    simp only [empty,StringTransducers.rewriteBits,he,List.append_nil]
  have hCmd' : cmd view = command (tup [view,unary localRound]) := by
    change command (tup [identity view,pos view]) = _
    rw [hId,hPos']
  refine ⟨hPrefix',?_⟩
  change pick (tup [enabled view,tup [empty view,cmd view]]) =
    (if start x ≤ tr.length ∧ localRound < rounds x ∧ pass = true then _ else [])
  rw [hValid,hEmpty',hCmd']
  by_cases hStart' : start x ≤ tr.length
  · by_cases hRange : localRound < rounds x
    · cases pass
      · rw [if_neg (Nat.not_lt_of_ge hStart'),if_pos hRange,
          if_neg (by simp [hStart',hRange])]
        exact hp _ 0 (by simp)
      · rw [if_neg (Nat.not_lt_of_ge hStart'),if_pos hRange,if_pos ⟨hStart',hRange,rfl⟩]
        exact hp _ 1 (by simp)
    · rw [if_neg (Nat.not_lt_of_ge hStart'),if_neg hRange,if_neg (fun h => hRange h.2.1)]
      exact hp _ 0 (by simp)
  · rw [if_pos (Nat.lt_of_not_ge hStart'),if_neg (fun h => hStart' h.1)]
    exact hp _ 0 (by simp)

end QSampVerif
