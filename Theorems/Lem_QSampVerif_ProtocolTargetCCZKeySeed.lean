import Theorems.Lem_QSampVerif_ProtocolTargetCCZReadProgram
import Theorems.Lem_QSampVerif_ProtocolTargetLiveCapacity
import Theorems.Lem_QSampVerif_ProtocolCCZTypedKeyState

set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1800000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic TrapCode TriorthogonalCCZ

/-- The initial state is local to a single target injection. The first
three incoming roles contain the retained Section 10 magic triple; the
last three contain the actual current target operands. -/
def targetCCZInitialKeyState {v ambient : ℕ} (place : Fin 6 × Fin (3*7^v) ↪ Fin ambient)
    (keys : RegisterKeys v 6) : NativeCCZKeyState v :=
  (NativeCCZKeyState.initial ambient 1).writePads (packetKeyAddress place (by positivity)) keys

theorem targetCCZInitialKeyState_padsLength {v ambient : ℕ} (place : Fin 6 × Fin (3*7^v) ↪ Fin ambient)
    (keys : RegisterKeys v 6) : (targetCCZInitialKeyState place keys).pads.length = ambient := by
  rw [targetCCZInitialKeyState,NativeCCZKeyState.writePads_length]
  exact List.length_replicate

theorem targetCCZInitialKeyState_fits {v ambient : ℕ} (place : Fin 6 × Fin (3*7^v) ↪ Fin ambient)
    (keys : RegisterKeys v 6) :
    (targetCCZInitialKeyState place keys).verifierState.Fits ambient 1 (3*7^v) := by
  apply NativeCCZKeyState.verifierState_fits
  · exact targetCCZInitialKeyState_padsLength place keys
  · exact List.length_replicate
  · intro b hb
    change b ∈ List.replicate 42 ([] : Str) at hb
    have he := List.eq_of_mem_replicate hb
    simp [he]

/-- Every incoming slot reads its current key, even if a fallback
identifier on that physical slot was assigned earlier in the protocol. -/
theorem targetCCZInitialKeyState_live {v ambient : ℕ} {roster : List Str}
    (place : Fin 6 × Fin (3*7^v) ↪ Fin ambient) (keys : RegisterKeys v 6)
    (fallback : Fin 6 → NativeRosterKeyOrigin v roster) (r : Fin 6) :
    (targetCCZInitialKeyState place keys).live place fallback r = keys r := by
  let indices := packetKeyAddress place (by positivity)
  let initial := NativeCCZKeyState.initial (v := v) ambient 1
  let put (pads : List (Option (Pad (Positions v)))) (j : Fin 6) := pads.set (indices j) (some (keys j))
  have hIndices : Function.Injective indices := packetKeyAddress_injective place (by positivity)
  have hKeep (rs : List (Fin 6)) (pads : List (Option (Pad (Positions v))))
      (hMiss : ∀ j ∈ rs, indices j ≠ indices r) :
      (rs.foldl put pads)[indices r]? = pads[indices r]? := by
    induction rs generalizing pads with
    | nil => rfl
    | cons j rest ih =>
      rw [List.foldl_cons,ih _ (fun a ha => hMiss a (List.mem_cons_of_mem _ ha))]
      change (pads.set (indices j) (some (keys j)))[indices r]? = pads[indices r]?
      exact List.getElem?_set_ne (hMiss j List.mem_cons_self)
  have hTrack (rs : List (Fin 6)) (hn : rs.Nodup) (hr : r ∈ rs) (pads : List (Option (Pad (Positions v))))
      (hi : indices r < pads.length) : (rs.foldl put pads)[indices r]? = some (some (keys r)) := by
    induction rs generalizing pads with
    | nil => contradiction
    | cons j rest ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hr with rfl | hr
      · rw [hKeep _ _ (fun a ha he => (List.nodup_cons.mp hn).1 (hIndices he ▸ ha))]
        exact List.getElem?_set_self hi
      · exact ih (List.nodup_cons.mp hn).2 hr (put pads j) (by simpa only [put,List.length_set] using hi)
  have hAt : (List.finRange 6 |>.foldl put initial.pads)[indices r]? = some (some (keys r)) :=
    hTrack _ (List.nodup_finRange 6) (List.mem_finRange r) initial.pads
      (by
        change (place (r,⟨0,by positivity⟩)).val < (List.replicate ambient (none : Option (Pad (Positions v)))).length
        rw [List.length_replicate]
        exact (place (r,⟨0,by positivity⟩)).isLt)
  change ((List.finRange 6 |>.foldl put initial.pads)[indices r]?.getD none).getD _ = _
  rw [hAt]
  rfl

/-- Seed the native key replay directly from the six currently active
address/key records and a fresh three-control arena. -/
theorem targetCCZInitialKeyState_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} (place : Fin 6 × Fin (3*7^v) ↪ Fin ambient) (keys : RegisterKeys v 6),
      f (tup [unary ambient,tup (List.ofFn fun r => targetLivePacket (fun j => place (r,j)) (keys r))]) =
        (targetCCZInitialKeyState place keys).verifierState.code := by
  obtain ⟨start,hStart,hs⟩ := nativeCCZInitialState_polytime
  obtain ⟨put,hPut,hp⟩ := nativePadStoreWrite_polytime 6
  obtain ⟨addresses,hAddresses,ha⟩ := targetPacketRecordAddresses_polytime
  obtain ⟨indices,hIndices,hi⟩ := packetKeyAddresses_polytime 6
  obtain ⟨pad,hPad,hpad⟩ := tupField_polytime (1 : Fin 2)
  obtain ⟨collect,hCollect,hc⟩ := StackMachineComposition.TupleMap.map_polytime (StringTransducers.selfDelim_polytime.comp hPad)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let one := StringTransducers.rewriteBits [true] [] (fun _ => [])
  have hOne : PolyTimeComputable one := StringTransducers.rewriteBits_polytime ..
  let initial (w : Str) := start (tup [field 0 w,one w])
  have hInitial : PolyTimeComputable initial := hStart.comp ((hField 0).tup2 hOne)
  let oldPads := field 0 ∘ initial
  let controls := field 1 ∘ initial
  have hOldPads : PolyTimeComputable oldPads := (hField 0).comp hInitial
  have hControls : PolyTimeComputable controls := (hField 1).comp hInitial
  let slots := indices ∘ addresses ∘ field 1
  have hSlots : PolyTimeComputable slots := hIndices.comp (hAddresses.comp (hField 1))
  let seeds := collect ∘ field 1
  have hSeeds : PolyTimeComputable seeds := hCollect.comp (hField 1)
  let next (w : Str) := put (tup [slots w,seeds w,oldPads w])
  have hNext : PolyTimeComputable next := by
    apply hPut.comp
    apply tuple_polytime [slots,seeds,oldPads]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hSlots
    · exact hSeeds
    · exact hOldPads
  refine ⟨fun w => tup [next w,controls w],hNext.tup2 hControls,?_⟩
  intro v ambient place keys
  let record (r : Fin 6) := targetLivePacket (fun j => place (r,j)) (keys r)
  let w := tup [unary ambient,tup (List.ofFn record)]
  have h0 : field 0 w = unary ambient := hF 0 ![unary ambient,tup (List.ofFn record)]
  have h1 : field 1 w = tup (List.ofFn record) := hF 1 ![unary ambient,tup (List.ofFn record)]
  let init := NativeCCZVerifierState.initial ambient 1
  have hInitial' : initial w = init.code := by
    change start (tup [field 0 w,one w]) = _
    rw [h0,show one w = unary 1 by simp [one,StringTransducers.rewriteBits,unary],hs]
  have hPads' : oldPads w = tup init.pads := (congrArg (field 0) hInitial').trans (hF 0 ![tup init.pads,tup init.controls])
  have hControls' : controls w = tup init.controls := (congrArg (field 1) hInitial').trans (hF 1 ![tup init.pads,tup init.controls])
  let first := packetKeyAddress place (by positivity)
  have hSlots' : slots w = tup (List.ofFn fun r => unary (first r)) := by
    change indices (addresses (field 1 w)) = _
    rw [h1]
    let pairs (r : Fin 6) := (wireList (List.ofFn fun j => place (r,j)),nativePacketKey (keys r))
    have hadd : addresses (tup (List.ofFn record)) = packetRows place := by
      simpa only [record,targetLivePacket,List.map_ofFn,Function.comp_def,packetRows,pairs] using ha (List.ofFn pairs)
    rw [hadd]
    exact hi place (by positivity)
  have hSeeds' : seeds w = nativePacketKeys keys := by
    change collect (field 1 w) = _
    rw [h1,hc]
    have hKey (r : Fin 6) : pad (record r) = nativePacketKey (keys r) :=
      hpad ![wireList (List.ofFn fun j => place (r,j)),nativePacketKey (keys r)]
    change (List.ofFn record).flatMap (fun s => selfDelim (pad s)) = (List.ofFn fun r => nativePacketKey (keys r)).flatMap selfDelim
    rw [List.ofFn_eq_map,List.ofFn_eq_map,List.flatMap_map,List.flatMap_map]
    exact List.flatMap_congr (fun r _ => congrArg selfDelim (hKey r))
  change tup [put (tup [slots w,seeds w,oldPads w]),controls w] = _
  rw [hSlots',hSeeds',hPads',hControls',nativePacketKeys,hp first _ init.pads (by
    intro r
    change (place (r,⟨0,by positivity⟩)).val < (List.replicate ambient ([] : Str)).length
    rw [List.length_replicate]
    exact (place (r,⟨0,by positivity⟩)).isLt),targetCCZInitialKeyState,
    NativeCCZKeyState.writePads_verifierState,NativeCCZKeyState.initial_verifierState]
  rfl

end QSampVerif
