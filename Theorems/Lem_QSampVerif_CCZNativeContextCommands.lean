import Theorems.Lem_QSampVerif_CCZNativeVerifierContext
import Theorems.Lem_QSampVerif_CCZNativeContextCausality

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2300000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

private noncomputable def phaseEval {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (round : CCZDistillationRound) : EvalCircuit :=
  match round with
  | .outerEncoder => nativeOuterEncoderEval (CCZTreeNode.placePackets (cczEncoderPacket node) P.place)
  | .use i s => packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node member split tracks i s)
  | .syndrome => nativeSyndromeEval (CCZTreeNode.placePackets (node.syndromePacket member) P.place)
  | .outerDecoder => nativeOuterDecoderEval (CCZTreeNode.placePackets (node.decoderInputPacket member) P.place)
  | .decoderH g => nativeBellReadEval (pairs := 1) (CCZTreeNode.placePackets (cczDecoderBellPacket node member g) P.place)

private theorem phaseEval_wires {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (round : CCZDistillationRound) : (phaseEval P split tracks node member round).N = ambient := by
  cases round <;> rfl

/-- The literal evaluator of one native CCZ round on the original
placed prover core. For a decoder H, the third key role is its
recipient and only the first two packets are physically read. -/
noncomputable def CCZGlobalPreparationLayout.roundEval {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (k : Fin cczDistillationNodeRounds) : EvalCircuit :=
  phaseEval P split tracks node member (cczDistillationRoundAt k)

theorem CCZGlobalPreparationLayout.roundEval_wires {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (k : Fin cczDistillationNodeRounds) : (P.roundEval split tracks node member k).N = ambient :=
  phaseEval_wires P split tracks node member (cczDistillationRoundAt k)

/-- Every native CCZ node command and its unpadded report fit the same
public capacities, including the two bundled CNOT preludes. -/
theorem CCZGlobalPreparationLayout.roundEval_capacity {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (k : Fin cczDistillationNodeRounds) :
    let E := P.roundEval split tracks node member k
    E.circ.flatten.length ≤ 195*(3*7^v) ∧ E.outW.length ≤ 36*(3*7^v) := by
  intro E
  change (phaseEval P split tracks node member (cczDistillationRoundAt k)).circ.flatten.length ≤ _ ∧
    (phaseEval P split tracks node member (cczDistillationRoundAt k)).outW.length ≤ _
  cases h : cczDistillationRoundAt k with
  | outerEncoder =>
    simp only [phaseEval,nativeOuterEncoderEval,packetCliffordEval_gateLength,packetCliffordEval_reportLength,
      List.length_map,outerEncoderWord_length,List.length_nil,zero_mul,Nat.zero_le,and_true]
    exact Nat.mul_le_mul_right _ (by decide)
  | use i s =>
    simp only [phaseEval,packetCliffordEval_gateLength,packetCliffordEval_reportLength]
    exact ⟨Nat.mul_le_mul_right _ ((cczUseReadGateWord_bound s).trans (by decide)),
      Nat.mul_le_mul_right _ ((cczUseReadWord_bound s).trans (by decide))⟩
  | syndrome =>
    have hRead : (syndromeXReadSites ++ syndromeZReadSites).length = 36 := by decide
    simp only [phaseEval,nativeSyndromeEval,packetCliffordEval_gateLength,packetCliffordEval_reportLength,
      nativeSyndromeGateWord_length,hRead,le_refl,and_self]
  | outerDecoder =>
    simp only [phaseEval,nativeOuterDecoderEval,packetCliffordEval_gateLength,packetCliffordEval_reportLength,
      List.length_map,outerDecoderWord_length,List.length_nil,zero_mul,Nat.zero_le,and_true]
    exact Nat.mul_le_mul_right _ (by decide)
  | decoderH g =>
    simp only [phaseEval,nativeBellReadEval,packetCliffordEval_gateLength,packetCliffordEval_reportLength,
      nativeBellReadGateWord_length,List.length_finRange]
    exact ⟨Nat.mul_le_mul_right _ (by decide),Nat.mul_le_mul_right _ (by decide)⟩

private theorem commandContextArgs_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ ambient gates reports width (readRows readOrigins writeRows writeOrigins : Str),
      f (tup [unary ambient,unary gates,unary reports,unary width,tup [readRows,readOrigins,writeRows,writeOrigins]]) =
        tup [unary ambient,unary gates,unary reports,readRows,unary width] := by
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  obtain ⟨read,hRead,hr⟩ := tupField_polytime (0 : Fin 4)
  let rows := read ∘ field 4
  let args := [field 0,field 1,field 2,rows,field 3]
  refine ⟨fun w => tup (args.map fun f => f w),UnaryTupleArithmetic.tuple_polytime args ?_,?_⟩
  · intro f hf
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hRead.comp (hField 4)
  intro ambient gates reports width r o u p
  let a : Fin 5 → Str := ![unary ambient,unary gates,unary reports,unary width,tup [r,o,u,p]]
  let w := tup (List.ofFn a)
  have hA (j : Fin 5) : field j w = a j := hF j a
  have hRows : rows w = r := (congrArg read (hA 4)).trans (hr ![r,o,u,p])
  change tup [field 0 w,field 1 w,field 2 w,rows w,field 3 w] = _
  rw [hA,hA,hA,hRows,hA]
  rfl

private theorem decoderHBellRows_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth)
    (member : CCZPublicMembers depth) (g : Fin 11),
      f (packetRows (CCZTreeNode.placePackets (cczDecoderHKeyPacket node member g) P.place)) =
        packetRows (CCZTreeNode.placePackets (cczDecoderBellPacket node member g) P.place) := by
  choose field hField hF using (fun r : Fin 3 => tupField_polytime r)
  refine ⟨fun w => tup [field 0 w,field 1 w],(hField 0).tup2 (hField 1),?_⟩
  intro v depth ambient before after P node member g
  let key := CCZTreeNode.placePackets (cczDecoderHKeyPacket node member g) P.place
  let bell := CCZTreeNode.placePackets (cczDecoderBellPacket node member g) P.place
  let word (r : Fin 3) := wireList (List.ofFn fun j : Fin (3*7^v) => key (r,j))
  let w := packetRows key
  have hAt (r : Fin 3) : field r w = word r := hF r word
  have hKey (r : Fin 2) (j : Fin (3*7^v)) : key (r.castAdd 1,j) = bell (r,j) := by
    change P.place (Sum.inr (node,(Fin.append (cczDecoderBellPacketChoice g) (fun _ : Fin 1 =>
      CCZPacketChoice.fixed (CCZNodeAuxPacket.decoderH g 1)) (r.castAdd 1)).selected (member node)),j) = _
    rw [Fin.append_left]
    rfl
  change tup [field 0 w,field 1 w] = packetRows bell
  rw [hAt,hAt]
  have h2 (r : Fin 2) : word (r.castAdd 1) = wireList (List.ofFn fun j : Fin (3*7^v) => bell (r,j)) :=
    congrArg wireList (congrArg List.ofFn (funext (hKey r)))
  have h0 := h2 0
  have h1 := h2 1
  change word 0 = _ at h0
  change word 1 = _ at h1
  rw [h0,h1]
  rfl

private theorem adjustBellCommandArgs_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth)
    (member : CCZPublicMembers depth) (g : Fin 11) (gates reports : ℕ),
      f (tup [unary ambient,unary gates,unary reports,
        packetRows (CCZTreeNode.placePackets (cczDecoderHKeyPacket node member g) P.place),unary (3*7^v)]) =
      tup [unary ambient,unary gates,unary reports,
        packetRows (CCZTreeNode.placePackets (cczDecoderBellPacket node member g) P.place),unary (3*7^v)] := by
  obtain ⟨bell,hBell,hb⟩ := decoderHBellRows_polytime
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let rows := bell ∘ field 3
  let args := [field 0,field 1,field 2,rows,field 4]
  refine ⟨fun w => tup (args.map fun f => f w),UnaryTupleArithmetic.tuple_polytime args ?_,?_⟩
  · intro f hf
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hBell.comp (hField 3)
  intro v depth ambient before after P node member g gates reports
  let r := packetRows (CCZTreeNode.placePackets (cczDecoderHKeyPacket node member g) P.place)
  let a : Fin 5 → Str := ![unary ambient,unary gates,unary reports,r,unary (3*7^v)]
  let w := tup (List.ofFn a)
  have hA (j : Fin 5) : field j w = a j := hF j a
  have hRows := (congrArg bell (hA 3)).trans (hb P node member g)
  change tup [field 0 w,field 1 w,field 2 w,bell (field 3 w),field 4 w] = _
  rw [hA,hA,hA,hRows,hA]
  rfl

private theorem useCommandDispatch_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth)
    (member : CCZPublicMembers depth) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10) (gates reports : ℕ),
      16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
      let place := P.useReadPlace node member split tracks i s
      f (tup [unary (finProdFinEquiv (i,s)).val,
        tup [unary ambient,unary gates,unary reports,packetRows place,unary (3*7^v)]]) =
        NativeProgramEncoding.evalProgram ambient gates reports
          (packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) place) le_rfl := by
  let E : Fin 14 × Fin 10 ≃ Fin 140 := finProdFinEquiv
  choose action hAction hAt using (fun s : Fin 10 => cczUseReadProgram_polytime s)
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let all (w : Str) := tup ((List.ofFn fun a : Fin 140 => action (E.symm a).2 ∘ pair 1).map fun f => f w)
  have hAll : PolyTimeComputable all := by
    apply UnaryTupleArithmetic.tuple_polytime
    intro f hf
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hf
    exact (hAction (E.symm a).2).comp (hPair 1)
  refine ⟨fun w => lookup (tup [pair 0 w,all w]),hLookup.comp ((hPair 0).tup2 hAll),?_⟩
  intro v depth ambient before after P node member split tracks i s gates reports hg hr place
  let a := E (i,s)
  let args := tup [unary ambient,unary gates,unary reports,packetRows place,unary (3*7^v)]
  let w := tup [unary a.val,args]
  have hW : pair 1 w = args := hP 1 ![unary a.val,args]
  change lookup (tup [pair 0 w,all w]) = _
  rw [show pair 0 w = unary a.val from hP 0 ![unary a.val,args]]
  unfold all
  rw [List.map_ofFn,hl _ _ (by simp only [List.length_ofFn]; exact a.isLt),List.getElem_ofFn]
  change action (E.symm a).2 (pair 1 w) = _
  rw [hW,show E.symm a = (i,s) from E.symm_apply_apply (i,s)]
  exact hAt s place gates reports ((Nat.mul_le_mul_right _ (cczUseReadGateWord_bound s)).trans hg)
    ((Nat.mul_le_mul_right _ (cczUseReadWord_bound s)).trans hr)

private theorem decoderCommand_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n m : ℕ} (place : Fin 42 × Fin n ↪ Fin m) (gates reports : ℕ), 177*n ≤ gates →
      f (tup [unary m,unary gates,unary reports,packetRows place,unary n]) =
        NativeProgramEncoding.evalProgram m gates reports (nativeOuterDecoderEval place) le_rfl := by
  exact nativeOuterDecoderProgram_polytime.imp (fun f hf =>
    ⟨hf.1,fun p gates reports hG => hf.2 p gates reports (by simpa only [outerDecoderWord_length] using hG)⟩)

/-- The evaluator command and checked reply use exactly the same placed
context. A single polynomial-time dispatcher covers all native rounds. -/
theorem cczRoundProgramFromContext_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth)
    (member : CCZPublicMembers depth) (k : Fin cczDistillationNodeRounds) (gates reports : ℕ),
      195*(3*7^v) ≤ gates → 36*(3*7^v) ≤ reports →
      f (tup [unary k.val,tup [unary ambient,unary gates,unary reports,unary (3*7^v),
        P.roundPacketContext split tracks node member k]]) =
        NativeProgramEncoding.evalProgram ambient gates reports (P.roundEval split tracks node member k)
          (P.roundEval_wires split tracks node member k).le := by
  obtain ⟨pre,hPre,hp⟩ := commandContextArgs_polytime
  obtain ⟨encode,hEncode,he⟩ := nativeOuterEncoderProgram_polytime
  obtain ⟨use,hUse,hu⟩ := useCommandDispatch_polytime
  obtain ⟨syndrome,hSyndrome,hsy⟩ := nativeSyndromeProgram_polytime
  obtain ⟨decode,hDecode,hd⟩ := decoderCommand_polytime
  obtain ⟨bell,hBell,hb⟩ := nativeBellReadProgram_polytime 1
  obtain ⟨adjust,hAdjust,ha⟩ := adjustBellCommandArgs_polytime
  let finish (_ : Fin 11) := bell ∘ adjust
  obtain ⟨dispatch,hDispatch,h⟩ := nativeCCZNodeDispatcher_polytime hEncode hUse hSyndrome hDecode
    (finishH := finish) (fun _ => hBell.comp hAdjust)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let data := pre ∘ field 1
  have hData : PolyTimeComputable data := hPre.comp (hField 1)
  let args (w : Str) := tup [field 0 w,data w,data w]
  have hArgs : PolyTimeComputable args := by
    apply UnaryTupleArithmetic.tuple_polytime [field 0,data,data]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals first | exact hField 0 | exact hData
  refine ⟨dispatch ∘ args,hDispatch.comp hArgs,?_⟩
  intro v depth ambient before after P node member k gates reports hg hr
  let q := tup [unary ambient,unary gates,unary reports,unary (3*7^v),P.roundPacketContext split tracks node member k]
  let w := tup [unary k.val,q]
  have hQ : field 1 w = q := hF 1 ![unary k.val,q]
  change dispatch (tup [field 0 w,data w,data w]) = _
  rw [show field 0 w = unary k.val from hF 0 ![unary k.val,q],h]
  have hDataAt : data w = pre q := congrArg pre hQ
  rw [hDataAt]
  have hPreCtx {reads writes : ℕ} (read : Fin reads ↪ CCZTreePacket depth) (write : Fin writes ↪ CCZTreePacket depth) :
      pre (tup [unary ambient,unary gates,unary reports,unary (3*7^v),P.packetContext read write]) =
        tup [unary ambient,unary gates,unary reports,packetRows (CCZTreeNode.placePackets read P.place),unary (3*7^v)] :=
    hp _ _ _ _ _ _ _ _
  unfold q CCZGlobalPreparationLayout.roundPacketContext
  change _ = NativeProgramEncoding.evalProgram ambient gates reports
    (phaseEval P split tracks node member (cczDistillationRoundAt k))
    (phaseEval_wires P split tracks node member (cczDistillationRoundAt k)).le
  cases cczDistillationRoundAt k <;> dsimp only
  case outerEncoder =>
    rw [hPreCtx]
    exact he _ _ _ (by omega)
  case use i s =>
    rw [hPreCtx]
    exact hu P node member split tracks i s gates reports (by omega) (by omega)
  case syndrome =>
    rw [hPreCtx]
    exact hsy _ _ _ (by rwa [nativeSyndromeGateWord_length]) hr
  case outerDecoder =>
    rw [hPreCtx]
    exact hd _ _ _ (by omega)
  case decoderH g =>
    rw [hPreCtx]
    change bell (adjust _) = _
    rw [ha P node member g gates reports]
    exact hb _ _ _ (by omega) (by omega)

/-- Later member choices leave the original public send word unchanged. -/
theorem CCZGlobalPreparationLayout.roundCommand_agrees {v depth ambient : ℕ}
    {before after : List PreparationTreeKind} (P : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (node : CCZTreeNode depth)
    (m m' : CCZPublicMembers depth) (k : Fin cczDistillationNodeRounds) (gates reports : ℕ)
    (hg : 195*(3*7^v) ≤ gates) (hr : 36*(3*7^v) ≤ reports)
    (hEarlier : ∀ u : CCZTreeNode depth, (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal node).val → m u = m' u)
    (hLocal : ∀ i g, cczMemberSignalRound i g < k.val → m node i g = m' node i g) :
    NativeProgramEncoding.evalProgram ambient gates reports (P.roundEval split tracks node m k)
      (P.roundEval_wires split tracks node m k).le =
    NativeProgramEncoding.evalProgram ambient gates reports (P.roundEval split tracks node m' k)
      (P.roundEval_wires split tracks node m' k).le := by
  obtain ⟨f,_,h⟩ := cczRoundProgramFromContext_polytime split tracks
  rw [← h P node m k gates reports hg hr,← h P node m' k gates reports hg hr,
    P.roundPacketContext_agrees split tracks node m m' k hEarlier hLocal]

/-- Uniform public send command for every native CCZ round. Its address
lookup uses the same chronological state and original roster as the
private typed reply step. -/
theorem cczRoundCommandFromState_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth)
    (k : Fin cczDistillationNodeRounds) (first : ℕ) (s : NativeCCZVerifierState) (gates reports : ℕ),
      42*(first+cczDistillationNodes depth) ≤ s.controls.length →
      (∀ entry ∈ s.controls, entry.length ≤ 2) →
      195*(3*7^v) ≤ gates → 36*(3*7^v) ≤ reports →
      f (tup [unary ambient,unary gates,unary reports,
        tup [unary k.val,unary (4^depth),unary (cczDistillationNodes depth),unary (cczTreeNodeOrdinal node).val,
          unary before.length,unary (3*7^v),unary first,s.code,tup P.roster]]) =
        NativeProgramEncoding.evalProgram ambient gates reports (P.roundEval split tracks node (cczStateMembers first s) k)
          (P.roundEval_wires split tracks node (cczStateMembers first s) k).le := by
  obtain ⟨ctx,hCtx,hc⟩ := cczRoundPlacedContextFromState_polytime split tracks
  obtain ⟨command,hCommand,hQ⟩ := cczRoundProgramFromContext_polytime split tracks
  choose outer hOuter hO using (fun j : Fin 4 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 9 => tupField_polytime j)
  let item (j : Fin 9) := field j ∘ outer 3
  have hItem (j : Fin 9) : PolyTimeComputable (item j) := (hField j).comp (hOuter 3)
  let options := [outer 0,outer 1,outer 2,item 5,ctx ∘ outer 3]
  let payload (w : Str) := tup (options.map fun f => f w)
  have hPayload : PolyTimeComputable payload := by
    apply UnaryTupleArithmetic.tuple_polytime options
    intro f hf
    simp only [options,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hOuter _ | exact hItem 5 | exact hCtx.comp (hOuter 3)
  refine ⟨fun w => command (tup [item 0 w,payload w]),hCommand.comp ((hItem 0).tup2 hPayload),?_⟩
  intro v depth ambient before after P node k first s gates reports hFit hWidth hG hR
  let a : Fin 9 → Str := ![unary k.val,unary (4^depth),unary (cczDistillationNodes depth),unary (cczTreeNodeOrdinal node).val,
    unary before.length,unary (3*7^v),unary first,s.code,tup P.roster]
  let q := tup (List.ofFn a)
  let b : Fin 4 → Str := ![unary ambient,unary gates,unary reports,q]
  let w := tup (List.ofFn b)
  have hAt (j : Fin 4) : outer j w = b j := hO j b
  have hP (j : Fin 9) : item j w = a j := (congrArg (field j) (hAt 3)).trans (hF j a)
  have hCtxAt : ctx (outer 3 w) = P.roundPacketContext split tracks node (cczStateMembers first s) k :=
    (congrArg ctx (hAt 3)).trans (hc P node k first s hFit hWidth)
  change command (tup [item 0 w,tup [outer 0 w,outer 1 w,outer 2 w,item 5 w,ctx (outer 3 w)]]) = _
  rw [hP,hAt,hAt,hAt,hP,hCtxAt]
  exact hQ P node (cczStateMembers first s) k gates reports hG hR

end QSampVerif.TriorthogonalCCZ
