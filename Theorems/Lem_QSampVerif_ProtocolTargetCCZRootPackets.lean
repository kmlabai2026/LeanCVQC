import Theorems.Lem_QSampVerif_ProtocolTargetRetainedKeys
import Theorems.Lem_QSampVerif_ProtocolCCZRun
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalPacketKeys
import Theorems.Lem_QSampVerif_CCZNativeUseOriginalKeyIds
import Theorems.Lem_QSampVerif_ProtocolTargetCCZOperands

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 11000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic TriorthogonalCCZ TrapCode

theorem cczTreeRoot_ordinal {depth : ℕ} (h : 0 < depth) :
    (cczTreeNodeOrdinal (cczTreeRoot h)).val = cczDistillationNodes depth-1 := by
  change (cczTreeNodeOrder depth).idxOf (cczTreeRoot h) = _
  rw [cczTreeNodeOrder_ordinal,cczTreeNodeOrder_length]
  change cczDistillationNodes depth-(cczTreeNodeOrder 1).length+0 = _
  rw [cczTreeNodeOrder_length]
  rfl

/-- The physical three packets surviving the original Section 10 root,
using its final authenticated member controls in the original node table. -/
noncomputable def targetCCZRootPlacement {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (hDepth : 0 < depth) (first : ℕ)
    (s : NativeCCZKeyState v) : Fin 3 × Fin (3*7^v) ↪ Fin ambient :=
  CCZTreeNode.placePackets (cczRetainedPacket (cczTreeRoot hDepth) (cczStateMembers first s.verifierState)) P.place

/-- The original roster record continues to identify the selected
endpoint even after the Section 10 feedback has updated its private pad. -/
noncomputable def targetCCZRootOrigin {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (hDepth : 0 < depth) (first : ℕ)
    (s : NativeCCZKeyState v) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2) (r : Fin 3) : NativeRosterKeyOrigin v P.roster :=
  let root := cczTreeRoot hDepth
  P.originalPacketKey (root.retainedPacket (cczStateMembers first s.verifierState) r) hDigits

/-- Extract the three surviving magic packets directly from the actual
Section 10 state, original root address and accepted roster. This
preserves both original coordinates and current typed Pauli pads. -/
theorem targetCCZRootPackets_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
      (P : CCZGlobalPreparationLayout v depth ambient before after) (hDepth : 0 < depth) (rootIndex : ℕ)
      (state : Option (NativeCCZKeyState v)) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2),
      (∀ s ∈ state, s.pads.length = ambient ∧
        42*((rootIndex+1)*cczDistillationNodes depth) ≤ s.controls.length ∧
        ∀ d ∈ s.controls,d.length ≤ 2) →
      let first := rootIndex*cczDistillationNodes depth
      f (tup [tup [unary before.length,unary (4^depth),unary (3*7^v),unary (cczDistillationNodes depth),unary rootIndex,tup P.roster],
        encOpt (state.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState))]) =
        encOpt (state.map fun s =>
          let place := targetCCZRootPlacement P hDepth first s
          let orig := targetCCZRootOrigin P hDepth first s hDigits
          tup [tup (targetRetainedPackets place orig s),tup (List.ofFn fun r => (orig r).code)]) := by
  obtain ⟨members,hMembers,hm⟩ := nativeCCZNodeMembers_polytime
  obtain ⟨placed,hPlaced,hp⟩ := cczRetainedRosterRows_polytime
  obtain ⟨origins,hOrigins,ho⟩ := cczAuxKeyIds_polytime retainedChoice
  obtain ⟨physical,hPhysical,hPhysicalAt⟩ := targetRetainedPackets_polytime
  obtain ⟨removeFlag,hRemoveFlag,hDrop⟩ := dropLeadingBit_polytime
  let nodes := argument (3 : Fin 6)
  let last := sub nodes (constant 1)
  let index := add (mul (argument (4 : Fin 6)) nodes) last
  let job := add (add (argument (0 : Fin 6)) (constant 14)) (mul (constant 271) last)
  obtain ⟨indices,hIndices,hi⟩ := repack_polytime
    (![fun a : Fin 6 → ℕ => a 4*a 3+(a 3-1),fun a => a 0+14+271*(a 3-1)] : Fin 2 → (Fin 6 → ℕ) → ℕ)
    (by intro j; fin_cases j; exact index; exact job)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 6 => tupField_polytime j)
  let cell (j : Fin 6) := field j ∘ pair 0
  have hCell (j : Fin 6) : PolyTimeComputable (cell j) := (hField j).comp (hPair 0)
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  let nfs := [cell 0,cell 1,cell 2,cell 3,cell 4,zero]
  let loc (w : Str) := indices (tup (nfs.map fun fn => fn w))
  have hLoc : PolyTimeComputable loc := by
    apply hIndices.comp
    apply tuple_polytime nfs
    intro fn hf
    simp only [nfs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hCell _ | exact StringTransducers.rewriteBits_polytime [] [] (fun _ => [])
  let addr j := pair j ∘ loc
  have hAddr (j : Fin 2) : PolyTimeComputable (addr j) := (hPair j).comp hLoc
  let selection (w : Str) := members (tup [addr 0 w,pair 1 w])
  have hSelection : PolyTimeComputable selection := hMembers.comp ((hAddr 0).tup2 (hPair 1))
  let ofRows (w : Str) := placed (tup [addr 1 w,cell 2 w,selection w,cell 5 w])
  have hRows : PolyTimeComputable ofRows := by
    apply hPlaced.comp
    apply tuple_polytime [addr 1,cell 2,selection,cell 5]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hAddr _ | exact hCell _ | exact hSelection
  let orig (w : Str) := origins (tup [addr 1 w,cell 1 w,selection w])
  have hOrig : PolyTimeComputable orig := by
    apply hOrigins.comp
    apply tuple_polytime [addr 1,cell 1,selection]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals first | exact hAddr _ | exact hCell _ | exact hSelection
  let header (w : Str) := tup [cell 2 w,cell 5 w,orig w,ofRows w]
  have hHdr : PolyTimeComputable header := by
    apply tuple_polytime [cell 2,cell 5,orig,ofRows]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hCell _ | exact hOrig | exact hRows
  let stateCode (w : Str) := true :: pair 1 w
  have hStateCode : PolyTimeComputable stateCode := (StringTransducers.prepend_polytime [true]).comp (hPair 1)
  let packets (w : Str) := removeFlag (physical (tup [header w,stateCode w]))
  have hPackets : PolyTimeComputable packets := hRemoveFlag.comp (hPhysical.comp (hHdr.tup2 hStateCode))
  let emit (w : Str) := true :: tup [packets w,orig w]
  have hEmit : PolyTimeComputable emit := (StringTransducers.prepend_polytime [true]).comp (hPackets.tup2 hOrig)
  obtain ⟨f,hf,h⟩ := nativeVerifierStateBind_polytime hEmit
  refine ⟨f,hf,?_⟩
  intro v depth ambient before after P hDepth rootIndex state hd hValid first
  let n := cczDistillationNodes depth
  let root := cczTreeRoot hDepth
  let a : Fin 6 → Str := ![unary before.length,unary (4^depth),unary (3*7^v),unary n,unary rootIndex,tup P.roster]
  let c := tup (List.ofFn a)
  change f (tup [c,encOpt (state.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState))]) = _
  rw [h]
  cases state with
  | none => rfl
  | some s =>
    let st := s.verifierState
    let b : Fin 2 → Str := ![c,st.code]
    let w := tup (List.ofFn b)
    have hB : pair 1 w = st.code := hP 1 b
    have hA (j : Fin 6) : cell j w = a j := (congrArg (field j) (hP 0 b)).trans (hF j a)
    have hN : 0 < n := by
      change 0 < cczDistillationNodes depth
      unfold cczDistillationNodes
      rw [← cczTreeNodeOrder_length]
      exact List.length_pos_of_mem (cczTreeNodeOrder_mem root)
    have hOrd : (cczTreeNodeOrdinal root).val = n-1 := cczTreeRoot_ordinal hDepth
    let nodeBase := CCZGlobalPreparationLayout.firstNodeJob before root
    let node := first+(cczTreeNodeOrdinal root).val
    have hNodeBase : nodeBase = before.length+14+271*(n-1) := by
      unfold nodeBase CCZGlobalPreparationLayout.firstNodeJob cczNodeRosterBase
      rw [hOrd,CCZPreparedAuxPacket.cczDistillationNodeJobs_length]
      rfl
    have hLoc' : loc w = tup [unary node,unary nodeBase] := by
      change indices (tup [cell 0 w,cell 1 w,cell 2 w,cell 3 w,cell 4 w,zero w]) = _
      have hZero : zero w = [] := by simp [zero,StringTransducers.rewriteBits]
      rw [hA,hA,hA,hA,hA,hZero]
      have hInput : tup [a 0,a 1,a 2,a 3,a 4,[]] = input (![before.length,4^depth,3*7^v,n,rootIndex,0]) := rfl
      rw [hInput,hi]
      change tup [unary (rootIndex*n+(n-1)),unary (before.length+14+271*(n-1))] =
        tup [unary (first+(cczTreeNodeOrdinal root).val),unary nodeBase]
      rw [hOrd,hNodeBase]
    have hAddr' (j : Fin 2) : addr j w = (![unary node,unary nodeBase] : Fin 2 → Str) j :=
      (congrArg (pair j) hLoc').trans (hP j ![unary node,unary nodeBase])
    obtain ⟨hPad,hCtrl,hDigits⟩ := hValid s (by simp)
    have hCtrl' : 42*(node+1) ≤ st.controls.length := by
      change 42*(first+(cczTreeNodeOrdinal root).val+1) ≤ s.controls.length
      rw [hOrd,show first+(n-1)+1 = (rootIndex+1)*n by
        change rootIndex*n+(n-1)+1 = (rootIndex+1)*n
        rw [Nat.add_mul,Nat.one_mul]; omega]
      exact hCtrl
    let member := cczStateMembers (depth := depth) first st
    have hSelection' : selection w = cczPublicMemberWord (member root) := by
      change members (tup [addr 0 w,pair 1 w]) = _
      rw [show addr 0 w = unary node from hAddr' 0,hB]
      exact hm _ _ hCtrl' hDigits
    let place := targetCCZRootPlacement P hDepth first s
    let origin := targetCCZRootOrigin P hDepth first s hd
    have hRows' : ofRows w = packetRows place := by
      change placed (tup [addr 1 w,cell 2 w,selection w,cell 5 w]) = _
      rw [show addr 1 w = unary nodeBase from hAddr' 1,show cell 2 w = unary (3*7^v) from hA 2,
        show cell 5 w = tup P.roster from hA 5,hSelection']
      exact hp (P.nodeRoster root) root member P.place (P.nodeRoster_wire root)
    have hOrig' : orig w = tup (List.ofFn fun r => (origin r).code) := by
      change origins (tup [addr 1 w,cell 1 w,selection w]) = _
      rw [show addr 1 w = unary nodeBase from hAddr' 1,show cell 1 w = unary (4^depth) from hA 1,hSelection',ho]
      apply congrArg tup
      apply congrArg List.ofFn
      funext r
      change (cczUseAuxKeyId nodeBase depth ((retainedChoice r).selected (member root))).code =
        (P.originalPacketKey (root.retainedPacket member r) hd).code
      rw [P.originalPacketKey_code,retainedChoice_selected]
      rfl
    have hPackets' : packets w = tup (targetRetainedPackets place origin s) := by
      change removeFlag (physical (tup [tup [cell 2 w,cell 5 w,orig w,ofRows w],true :: pair 1 w])) = _
      rw [hA,hA,hOrig',hRows',hB]
      change removeFlag (physical (tup [tup [unary (3*7^v),tup P.roster,tup (List.ofFn fun r => (origin r).code),packetRows place],
        encOpt ((some s).map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState))])) = _
      rw [hPhysicalAt place origin (some s) (by
        intro q hq
        exact Option.mem_some_iff.mp hq ▸ hPad)]
      exact hDrop true _
    change true :: tup [packets w,orig w] = _
    rw [hPackets',hOrig']
    rfl

end QSampVerif
