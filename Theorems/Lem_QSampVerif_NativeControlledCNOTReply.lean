import Theorems.Lem_QSampVerif_NativeControlledCNOTFrame
import Theorems.Lem_QSampVerif_UnaryTupleLookup

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif.GardenHose

open QAlgorithms QAlgorithms.Complexity PauliBinary TrapCode HonestSourceEval UnaryTupleArithmetic
  TriorthogonalCCZ

/-- Decode the eight original Bell pairs and apply the selected gadget's
frame to the saved output packets only if every pair passes. -/
noncomputable def nativeControlledCNOTResult {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (track : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (c : Bool)
    (keys : RegisterKeys v (8*2)) (output : RegisterKeys v 4) (raw : Qubits ((8*2)*(3*7^v))) : Option Str :=
  (decodeBellPairs v 8 π (fun j => keys (bellReadAddressPair j 0)) (fun j => keys (bellReadAddressPair j 1))
    (nativeBellRawPair raw)).map fun labels =>
      let i := layerReports track (splitLayerLabels split labels).1
      let o := layerReports track (splitLayerLabels split labels).2
      nativePacketKeys (updateOutputKeys track π output (gadgetOutputFrames cnotFrameUpdate c i o))

private theorem nativeControlledCNOTReplyForBit_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (track : Fin 4 ≃ Bool × Fin 2) (c : Bool) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v (8*2)) (output : RegisterKeys v 4)
      (raw : Qubits ((8*2)*(3*7^v))) (padding : Str),
      f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys keys,nativePacketKeys output,
        List.ofFn raw ++ padding]) = encOpt (nativeControlledCNOTResult split track π c keys output raw) := by
  obtain ⟨bell,hBell,hb⟩ := nativeBellReadReply_polytime 8
  obtain ⟨valid,hValid,hv⟩ := nativeBellLabelTableAccepted_polytime 8
  obtain ⟨update,hUpdate,hu⟩ := nativeControlledCNOTKeys_polytime split track c
  obtain ⟨branch,hBranch,hbch⟩ := unaryTupleLookup_polytime
  obtain ⟨index,hIndex,hi⟩ := FiniteStateReadout.bounded_polytime 1 (fun w : Str => unary (w.getD 0 false).toNat)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let rawArgs (w : Str) := tup [field 0 w,field 1 w,field 2 w,field 4 w]
  have hRawArgs : PolyTimeComputable rawArgs := by
    apply tuple_polytime [field 0,field 1,field 2,field 4]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> exact hField _
  let labels := bell ∘ rawArgs
  have hLabels : PolyTimeComputable labels := hBell.comp hRawArgs
  let select := index ∘ valid ∘ labels
  have hSelect : PolyTimeComputable select := hIndex.comp (hValid.comp hLabels)
  let frameArgs (w : Str) := tup [field 0 w,field 1 w,field 3 w,labels w]
  have hFrameArgs : PolyTimeComputable frameArgs := by
    apply tuple_polytime [field 0,field 1,field 3,labels]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hField 3
    · exact hLabels
  let reject := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hReject : PolyTimeComputable reject := StringTransducers.rewriteBits_polytime ..
  let accept := (fun w : Str => true :: w) ∘ update ∘ frameArgs
  have hAccept : PolyTimeComputable accept := (StringTransducers.prepend_polytime [true]).comp (hUpdate.comp hFrameArgs)
  refine ⟨fun w => branch (tup [select w,tup [reject w,accept w]]),
    hBranch.comp (hSelect.tup2 (hReject.tup2 hAccept)),?_⟩
  intro v π keys output raw padding
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let bits := List.ofFn raw ++ padding
  let a : Fin 5 → Str := ![unary (7^v),perm,nativePacketKeys keys,nativePacketKeys output,bits]
  let w := tup (List.ofFn a)
  let get (j : Fin 8) := decodeBell v π (keys (bellReadAddressPair j 0)) (keys (bellReadAddressPair j 1))
    (nativeBellRawPair raw j)
  let word := tup (List.ofFn fun j => nativeBellLabelCode (get j))
  have hA (j : Fin 5) : field j w = a j := hF j a
  have hArgs : rawArgs w = tup [unary (7^v),perm,nativePacketKeys keys,bits] := by
    change tup [field 0 w,field 1 w,field 2 w,field 4 w] = _
    rw [hA,hA,hA,hA]
    rfl
  have hWord : labels w = word := (congrArg bell hArgs).trans (hb π keys raw padding)
  have hS : select w = unary (decide (∀ j, (get j).isSome)).toNat := by
    change index (valid (labels w)) = _
    rw [hWord,show valid word = [decide (∀ j, (get j).isSome)] from hv get,hi _ (by simp)]
    rfl
  have hReject' : reject w = [false] := by simp [reject,StringTransducers.rewriteBits]
  change branch (tup [select w,tup [reject w,accept w]]) = _
  rw [hReject',hS]
  unfold nativeControlledCNOTResult decodeBellPairs
  by_cases hall : ∀ j, (get j).isSome
  · have hTrue : decide (∀ j, (get j).isSome) = true := decide_eq_true hall
    rw [hTrue,dif_pos hall]
    change branch (tup [unary 1,tup [[false],accept w]]) = _
    rw [hbch _ _ (by simp)]
    let decoded (j : Fin 8) := (get j).get (hall j)
    have hDecodeWord : word = tup (List.ofFn fun j => nativeBellLabelCode (some (decoded j))) := by
      unfold word
      apply congrArg (tup ∘ List.ofFn)
      funext j
      exact congrArg nativeBellLabelCode (Option.some_get (hall j)).symm
    change true :: update (frameArgs w) = _
    have hF' : frameArgs w = tup [unary (7^v),perm,nativePacketKeys output,word] := by
      change tup [field 0 w,field 1 w,field 3 w,labels w] = _
      rw [hA,hA,hA,hWord]
      rfl
    rw [hF',hDecodeWord,hu]
    rfl
  · have hFalse : decide (∀ j, (get j).isSome) = false := decide_eq_false hall
    rw [hFalse,dif_neg hall]
    change branch (tup [unary 0,tup [[false],accept w]]) = _
    rw [hbch _ _ (by simp)]
    rfl

/-- Use the verifier's decoded control bit while the raw records retain
the physical masked member's report order. -/
theorem nativeControlledCNOTReply_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (track : Fin 4 ≃ Bool × Fin 2) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (c : Bool) (keys : RegisterKeys v (8*2)) (output : RegisterKeys v 4)
      (raw : Qubits ((8*2)*(3*7^v))) (padding : Str),
      f (tup [[c],tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys keys,
        nativePacketKeys output,List.ofFn raw ++ padding]]) = encOpt (nativeControlledCNOTResult split track π c keys output raw) := by
  obtain ⟨zero,hZero,hz⟩ := nativeControlledCNOTReplyForBit_polytime split track false
  obtain ⟨one,hOne,ho⟩ := nativeControlledCNOTReplyForBit_polytime split track true
  obtain ⟨branch,hBranch,hb⟩ := unaryTupleLookup_polytime
  obtain ⟨index,hIndex,hi⟩ := FiniteStateReadout.bounded_polytime 1 (fun w : Str => unary (w.getD 0 false).toNat)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  refine ⟨fun w => branch (tup [index (pair 0 w),tup [zero (pair 1 w),one (pair 1 w)]]),
    hBranch.comp ((hIndex.comp (hPair 0)).tup2 ((hZero.comp (hPair 1)).tup2 (hOne.comp (hPair 1)))),?_⟩
  intro v π c keys output raw padding
  let payload := tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys keys,
    nativePacketKeys output,List.ofFn raw ++ padding]
  let w := tup [[c],payload]
  have h0 : pair 0 w = [c] := hP 0 ![[c],payload]
  have h1 : pair 1 w = payload := hP 1 ![[c],payload]
  change branch (tup [index (pair 0 w),tup [zero (pair 1 w),one (pair 1 w)]]) = _
  rw [h0,h1,hi _ (by simp)]
  cases c
  · change branch (tup [unary 0,tup [zero payload,one payload]]) = _
    rw [hb _ _ (by simp)]
    exact hz π keys output raw padding
  · change branch (tup [unary 1,tup [zero payload,one payload]]) = _
    rw [hb _ _ (by simp)]
    exact ho π keys output raw padding

end QSampVerif.GardenHose
