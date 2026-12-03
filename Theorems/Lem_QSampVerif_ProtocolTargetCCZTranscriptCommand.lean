import Theorems.Lem_QSampVerif_ProtocolTargetCCZAuthenticatedReplay
import Theorems.Lem_QSampVerif_ProtocolTargetCCZReadProgram

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout TriorthogonalCCZ TrapCode
open NativeProgramEncoding

/-- A target CCZ reads the placed native circuit for its actual partial reply state. -/
def TargetCCZTranscriptCommandSpec (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (f : Str → Str) : Prop :=
  ∀ {v base height ambient : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
    (incoming : Fin 6 → Str) (G : TargetCCZInjectionGeometry R incoming ambient)
    (fallback : Fin 6 → NativeRosterKeyOrigin v roster) (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
    (keys : RegisterKeys v 6),
    (∀ r, incoming r = targetLivePacket (fun j => G.incomingPlace (r,j)) (keys r)) →
    ∀ (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (prefixStart gates reports : ℕ)
      (i : Fin (compiledTargetWord lam C).length) (s : Fin 10),
      16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
      let x := commonInput lam C
      let rows := tup (List.ofFn incoming)
      let header := tup [unary (3*7^v),unary (4^height),unary base,tup roster]
      let context := targetCCZReplayRequestContext header rows (tup (List.ofFn fun g => (fallback g).code))
        (unary (7^v)) (wireList (List.ofFn (flatTrapPermutation π))) (tup (List.ofFn fun g => [order g]))
      let start := prefixStart+targetReadGateStart lam C i.val
      let completed := List.range (min (tr.length-start) s.val)
      let raw (r : ℕ) := ((((tr[start+r]?).map Prod.snd).getD []).take (V.msgBound x))
      let update := targetCCZNativeAdvance G fallback split tracks π order
      let state := completed.foldl (fun st r => st.bind (update r (raw r)))
        (some (targetCCZInitialKeyState G.incomingPlace keys))
      f (tup [V.view x tape tr,unary i.val,unary s.val,unary ambient,unary gates,unary reports,
        unary (3*7^v),rows,context,unary prefixStart]) =
        (state.map fun st =>
          let place := targetCCZReadPlacement split tracks (st.verifierState.member 0 0) s G.place
          evalProgram ambient gates reports (packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) place) le_rfl).getD []

/-- Read the next native target CCZ cut after replaying precisely its
completed clipped replies. The command uses the current member choices
and addresses from the same typed check state as the feedback. -/
theorem targetCCZTranscriptCommand_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ TargetCCZTranscriptCommandSpec split tracks f := by
  obtain ⟨replay,hReplay,hr⟩ := targetCCZAuthenticatedReplay_polytime split tracks
  obtain ⟨members,hMembers,hm⟩ := targetCCZCurrentMembers_polytime
  obtain ⟨emit,hEmit,he⟩ := targetCCZReadProgram_polytime split tracks
  obtain ⟨removeFlag,hRemoveFlag,hDrop⟩ := dropLeadingBit_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 10 => tupField_polytime j)
  let p : Fin 8 → Fin 10 := ![0,1,2,3,6,7,8,9]
  let fs := List.ofFn (field ∘ p)
  let packetReplay (w : Str) := replay (tup (fs.map fun fn => fn w))
  have hPacketReplay : PolyTimeComputable packetReplay := by
    apply hReplay.comp
    apply tuple_polytime fs
    intro fn hf
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
    exact hField (p j)
  let F (j : Fin 10) := field j ∘ pair 0
  have hF' (j : Fin 10) : PolyTimeComputable (F j) := (hField j).comp (hPair 0)
  obtain ⟨headerOf,hHeaderOf,hHeader⟩ := tupField_polytime (0 : Fin 6)
  let word (w : Str) := tup [headerOf (F 8 w),members (pair 1 w),F 7 w]
  have hWord : PolyTimeComputable word := by
    apply tuple_polytime [headerOf ∘ F 8,members ∘ pair 1,F 7]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hHeaderOf.comp (hF' 8)
    · exact hMembers.comp (hPair 1)
    · exact hF' 7
  let args (w : Str) := tup [F 3 w,F 4 w,F 5 w,F 6 w,word w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [F 3,F 4,F 5,F 6,word]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hF' _ | exact hWord
  let run (w : Str) := true :: emit (tup [F 2 w,args w])
  have hRun : PolyTimeComputable run := (StringTransducers.prepend_polytime [true]).comp (hEmit.comp ((hF' 2).tup2 hArgs))
  obtain ⟨bind,hBind,hb⟩ := nativeVerifierStateBind_polytime hRun
  have hIdentity : PolyTimeComputable (id : Str → Str) := by
    have hid : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits,List.flatMap_singleton']
    exact hid ▸ StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => removeFlag (bind (tup [w,packetReplay w])),
    hRemoveFlag.comp (hBind.comp (hIdentity.tup2 hPacketReplay)),?_⟩
  intro v base height ambient roster R incoming G fallback π order keys hIncoming V lam C tape tr prefixStart gates reports
    i s hG hR x rows header context start completed raw update state
  let view := V.view x tape tr
  let a : Fin 10 → Str := ![view,unary i.val,unary s.val,unary ambient,unary gates,unary reports,unary (3*7^v),rows,context,unary prefixStart]
  let w := tup (List.ofFn a)
  have hA (j : Fin 10) : field j w = a j := hF j a
  have hReplay' : packetReplay w = encOpt (state.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
    change replay (tup (List.ofFn fun j : Fin 8 => field (p j) w)) = _
    simp only [hA]
    exact hr R incoming G fallback π order keys hIncoming V lam C tape tr prefixStart i ⟨s.val,by omega⟩
  have hStart : (targetCCZInitialKeyState G.incomingPlace keys).Valid ambient 1 :=
    NativeCCZKeyState.writePads_valid (NativeCCZKeyState.initial_valid ambient 1) _ keys
  have hFold (rs : List ℕ) (st : Option (NativeCCZKeyState v)) (h : ∀ q ∈ st, q.Valid ambient 1) :
      ∀ q ∈ rs.foldl (fun st r => st.bind (update r (raw r))) st, q.Valid ambient 1 := by
    induction rs generalizing st with
    | nil => exact h
    | cons r rs ih =>
      rw [List.foldl_cons]
      apply ih
      intro q hq
      obtain ⟨z,hz,hn⟩ := Option.mem_bind_iff.mp hq
      exact targetCCZNativeAdvance_valid G fallback split tracks π order r (raw r) (h z hz) hn
  have hValid : ∀ q ∈ state, q.Valid ambient 1 :=
    hFold completed _ (by intro q hq; simpa only [Option.mem_some_iff.mp hq] using hStart)
  change removeFlag (bind (tup [w,packetReplay w])) = _
  rw [hReplay',hb]
  cases h : state with
  | none => exact hDrop false []
  | some st =>
    let stCode := st.verifierState.code
    let b : Fin 2 → Str := ![w,stCode]
    let input := tup (List.ofFn b)
    have hV := hValid st (by rw [h]; simp)
    have hM : members stCode = tup (List.ofFn fun g : Fin 3 => unary (st.verifierState.member 0 0 g).toNat) :=
      hm _ (by simp [NativeCCZKeyState.verifierState,hV.2.1]) hV.2.2
    have hFAt (j : Fin 10) : F j input = a j := (congrArg (field j) (hP 0 b)).trans (hA j)
    have hHdr : headerOf context = header :=
      hHeader ![header,rows,tup (List.ofFn fun g => (fallback g).code),unary (7^v),
        wireList (List.ofFn (flatTrapPermutation π)),tup (List.ofFn fun g => [order g])]
    have hWord' : word input = tup [header,tup (List.ofFn fun g : Fin 3 => unary (st.verifierState.member 0 0 g).toNat),rows] := by
      change tup [headerOf (F 8 input),members (pair 1 input),F 7 input] = _
      rw [show F 8 input = context from hFAt 8,show F 7 input = rows from hFAt 7,
        show pair 1 input = stCode from hP 1 b,hM,hHdr]
    let member := st.verifierState.member 0 0
    let place := targetCCZReadPlacement split tracks member s G.place
    let role (r : Fin (cczUseReadRoleCount s)) :=
      Sum.map id TargetCCZAuxPacket.fromUseAddress (resolveUsePacket (fun _ => member) (cczUseReadRole split tracks 0 s r))
    have hRecord (r : Fin (cczUseReadRoleCount s)) :
        targetCCZUsePacketRecord R member incoming (cczUseReadRole split tracks 0 s r) =
          tup [wireList (List.ofFn fun j => place (r,j)),G.initialKey (role r)] := by
      rw [targetCCZUsePacketRecord_cases]
      exact G.recordAt (role r)
    change removeFlag (true :: emit (tup [F 2 input,tup [F 3 input,F 4 input,F 5 input,F 6 input,word input]])) = _
    rw [hDrop,hFAt,hFAt,hFAt,hFAt,hFAt,hWord']
    exact he s R member incoming place (fun r => G.initialKey (role r)) gates reports hRecord hG hR

end QSampVerif
