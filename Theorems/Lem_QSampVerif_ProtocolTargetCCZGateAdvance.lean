import Theorems.Lem_QSampVerif_ProtocolTargetCCZAuthenticatedReplay
import Theorems.Lem_QSampVerif_ProtocolTargetCCZAdvance

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1900000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout TriorthogonalCCZ TrapCode

private theorem constantWord_polytime (s : Str) : PolyTimeComputable (fun _ : Str => s) := by
  have he : StringTransducers.rewriteBits s [] (fun _ => []) = fun _ : Str => s := by
    funext w
    simp [StringTransducers.rewriteBits]
  exact he ▸ StringTransducers.rewriteBits_polytime ..

/-- The trusted target CCZ update replays all ten clipped replies before replacing the three logical records. -/
def TargetCCZTranscriptAdvanceSpec (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (f : Str → Str) : Prop :=
  ∀ {v base height ambient : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
    (incoming : Fin 6 → Str) (G : TargetCCZInjectionGeometry R incoming ambient)
    (fallback : Fin 6 → NativeRosterKeyOrigin v roster) (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
    (keys : RegisterKeys v 6),
    (∀ r, incoming r = targetLivePacket (fun j => G.incomingPlace (r,j)) (keys r)) →
    ∀ (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (prefixStart : ℕ) (i : Fin (compiledTargetWord lam C).length)
      (operands : Fin 3 → Fin (ambientWidth C.n (targetTicketBits lam C))) (live : List Str)
      (hLive : ∀ r, (operands r).val < live.length),
      (compiledTargetWord lam C)[i] = .ccz (operands 0) (operands 1) (operands 2) →
      (∀ r : Fin 3, incoming ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (.inr r)) = live[(operands r).val]'(hLive r)) →
      let x := commonInput lam C
      let start := prefixStart+targetReadGateStart lam C i.val
      start+10 ≤ tr.length →
      let header := tup [unary (3*7^v),unary (4^height),unary base,tup roster]
      let inRows := tup (List.ofFn incoming)
      let origins := tup (List.ofFn fun r => (fallback r).code)
      let context := targetCCZReplayRequestContext header inRows origins (unary (7^v))
        (wireList (List.ofFn (flatTrapPermutation π))) (tup (List.ofFn fun g => [order g]))
      let finishContext := tup [header,inRows,origins,wireList (List.ofFn operands),tup live]
      let raw (r : ℕ) := ((((tr[start+r]?).map Prod.snd).getD []).take (V.msgBound x))
      let advance := targetCCZNativeAdvance G fallback split tracks π order
      let state := (List.range 10).foldl (fun s r => s.bind (advance r (raw r)))
        (some (targetCCZInitialKeyState G.incomingPlace keys))
      let result (s : NativeCCZKeyState v) :=
        let member := s.verifierState.member 0 0
        let place := targetCCZSurvivorPlacement G member
        let origin (r : Fin 3) := targetCCZUseKeyOrigin R fallback member (targetCCZSurvivorChoice r)
        tup (targetCCZLiveUpdate operands (fun r => targetLivePacket (fun j => place (r,j)) (s.live place origin r)) live)
      f (tup [V.view x tape tr,unary i.val,unary ambient,unary (3*7^v),inRows,context,finishContext,unary prefixStart]) =
        encOpt (state.map result)

/-- Finish a literal target CCZ using all ten actual authenticated
replies. Only a successful physical trajectory may install the three
surviving packs at their original logical operand indices. -/
theorem targetCCZTranscriptAdvance_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ TargetCCZTranscriptAdvanceSpec split tracks f := by
  obtain ⟨replay,hReplay,hr⟩ := targetCCZAuthenticatedReplay_polytime split tracks
  obtain ⟨finish,hFinish,hf⟩ := targetCCZFinishGate_polytime
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  let replayFields := [field 0,field 1,(fun _ : Str => unary 10),field 2,field 3,field 4,field 5,field 7]
  let state (w : Str) := replay (tup (replayFields.map fun f => f w))
  have hState : PolyTimeComputable state := by
    apply hReplay.comp
    apply tuple_polytime replayFields
    intro f hf
    simp only [replayFields,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact constantWord_polytime _
  refine ⟨fun w => finish (tup [field 6 w,state w]),hFinish.comp ((hField 6).tup2 hState),?_⟩
  intro v base height ambient roster R incoming G fallback π order keys hIncoming V lam C tape tr prefixStart i ops live hLive
    hInstruction hCurrent x start hLength header inRows origins context finishContext raw advance final result
  let a : Fin 8 → Str := ![V.view x tape tr,unary i.val,unary ambient,unary (3*7^v),inRows,context,finishContext,unary prefixStart]
  let w := tup (List.ofFn a)
  have hA (j : Fin 8) : field j w = a j := hF j a
  have hCount : min (tr.length-start) 10 = 10 := Nat.min_eq_right (Nat.le_sub_of_add_le' hLength)
  have hState' : state w = encOpt (final.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
    change replay (tup [field 0 w,field 1 w,unary 10,field 2 w,field 3 w,field 4 w,field 5 w,field 7 w]) = _
    rw [hA,hA,hA,hA,hA,hA,hA]
    have hAt := hr R incoming G fallback π order keys hIncoming V lam C tape tr prefixStart i ⟨10,by decide⟩
    change replay (tup [a 0,a 1,unary 10,a 2,a 3,a 4,a 5,a 7]) =
      encOpt (((List.range (min (tr.length-start) 10)).foldl (fun s r => s.bind (advance r (raw r)))
        (some (targetCCZInitialKeyState G.incomingPlace keys))).map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) at hAt
    rw [hCount] at hAt
    exact hAt
  have hInitial : (targetCCZInitialKeyState G.incomingPlace keys).Valid ambient 1 :=
    NativeCCZKeyState.writePads_valid (NativeCCZKeyState.initial_valid ambient 1) _ keys
  have hKeep (rs : List ℕ) (s : Option (NativeCCZKeyState v)) (hValid : ∀ q ∈ s, q.Valid ambient 1) :
      ∀ q ∈ rs.foldl (fun s r => s.bind (advance r (raw r))) s, q.Valid ambient 1 := by
    induction rs generalizing s with
    | nil => exact hValid
    | cons r rs ih =>
      apply ih
      intro t ht
      cases s with
      | none => contradiction
      | some s => exact targetCCZNativeAdvance_valid G fallback split tracks π order r (raw r) (hValid s rfl) ht
  have hFinal (s : NativeCCZKeyState v) (hs : s ∈ final) :
      42 ≤ s.controls.length ∧ (∀ entry ∈ s.controls, entry.length ≤ 2) ∧ s.pads.length = ambient := by
    have hAt := hKeep (List.range 10) (some (targetCCZInitialKeyState G.incomingPlace keys))
      (fun q hq => by cases hq; exact hInitial) s hs
    refine ⟨?_,hAt.2.2,hAt.1⟩
    simp [hAt.2.1]
  change finish (tup [field 6 w,state w]) = _
  rw [show field 6 w = finishContext from hA 6,hState']
  exact hf R incoming G fallback final ops live hLive hFinal

end QSampVerif
