import Theorems.Lem_QSampVerif_ProtocolTargetCCZKeyOrigins
import Theorems.Lem_QSampVerif_ProtocolTargetCCZSurvivors
import Theorems.Lem_QSampVerif_ProtocolTargetCCZReadProgram
import Theorems.Lem_QSampVerif_ProtocolTargetLiveCapacity
import Theorems.Lem_QSampVerif_ProtocolCCZTypedKeyState

set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1900000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic TrapCode TriorthogonalCCZ

/-- Return the original physical endpoints of the three surviving target
packets with the actual pads in the completed native key state. -/
theorem targetCCZCompleteLivePackets_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v base height ambient : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
      (incoming : Fin 6 → Str) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
      (state : NativeCCZKeyState v) (place : Fin 3 × Fin (3*7^v) ↪ Fin ambient) (initialKey : Fin 3 → Str),
      42 ≤ state.controls.length → (∀ entry ∈ state.controls, entry.length ≤ 2) → state.pads.length = ambient →
      let member := state.verifierState.member 0 0
      (∀ r, R.packet (TargetCCZAuxPacket.fromUseAddress (CCZNodeAuxPacket.useOutput member 0 r)) =
        tup [wireList (List.ofFn fun j => place (r,j)),initialKey r]) →
      let origins (r : Fin 3) := targetCCZUseKeyOrigin R fallback member (targetCCZSurvivorChoice r)
      f (tup [tup [unary (3*7^v),unary (4^height),unary base,tup roster],
        tup (List.ofFn incoming),tup (List.ofFn fun r => (fallback r).code),state.verifierState.code]) =
        tup (List.ofFn fun r => targetLivePacket (fun j => place (r,j)) (state.live place origins r)) := by
  obtain ⟨locations,hLocations,hl⟩ := targetCCZSurvivorLocations_polytime
  obtain ⟨origins,hOrigins,ho⟩ := targetCCZUseKeyOrigins_polytime targetCCZSurvivorChoice
  obtain ⟨members,hMembers,hm⟩ := targetCCZCurrentMembers_polytime
  obtain ⟨addresses,hAddresses,ha⟩ := targetPacketRecordAddresses_polytime
  obtain ⟨keys,hKeys,hk⟩ := nativePlacedCurrentKeys_polytime 3
  obtain ⟨install,hInstall,hI⟩ := targetCCZOutputRecords_polytime
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  obtain ⟨pads,hPads,hPd⟩ := tupField_polytime (0 : Fin 2)
  let member := members ∘ field 3
  have hMember : PolyTimeComputable member := hMembers.comp (hField 3)
  let originHeader (w : Str) := tup [field 2 (field 0 w),field 1 (field 0 w)]
  have hOriginHeader : PolyTimeComputable originHeader := ((hField 2).comp (hField 0)).tup2 ((hField 1).comp (hField 0))
  let packed (w : Str) := locations (tup [field 0 w,member w,field 1 w])
  have hPacked : PolyTimeComputable packed := by
    apply hLocations.comp
    apply tuple_polytime [field 0,member,field 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals first | exact hField _ | exact hMember
  let currentOrigins (w : Str) := origins (tup [originHeader w,member w,field 2 w])
  have hCurrentOrigins : PolyTimeComputable currentOrigins := by
    apply hOrigins.comp
    apply tuple_polytime [originHeader,member,field 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hOriginHeader
    · exact hMember
    · exact hField _
  let currentRows := addresses ∘ packed
  have hCurrentRows : PolyTimeComputable currentRows := hAddresses.comp hPacked
  let width := field 0 ∘ field 0
  let roster := field 3 ∘ field 0
  let store := pads ∘ field 3
  let args := [width,roster,currentOrigins,currentRows,store]
  let liveKeys (w : Str) := keys (tup (args.map fun f => f w))
  have hLiveKeys : PolyTimeComputable liveKeys := by
    apply hKeys.comp
    apply tuple_polytime args
    intro f hf
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (hField 0).comp (hField 0)
    · exact (hField 3).comp (hField 0)
    · exact hCurrentOrigins
    · exact hCurrentRows
    · exact hPads.comp (hField 3)
  refine ⟨fun w => install (tup [packed w,liveKeys w]),hInstall.comp (hPacked.tup2 hLiveKeys),?_⟩
  intro v base height ambient original R incoming fallback state place initialKey hLen hDigits hSize publicMember hPlace origin
  let metaFields : Fin 4 → Str := ![unary (3*7^v),unary (4^height),unary base,tup original]
  let a : Fin 4 → Str := ![tup (List.ofFn metaFields),tup (List.ofFn incoming),tup (List.ofFn fun r => (fallback r).code),
    state.verifierState.code]
  let w := tup (List.ofFn a)
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hMeta (j : Fin 4) : field j (field 0 w) = metaFields j := (congrArg (field j) (hA 0)).trans (hF j metaFields)
  have hMember' : member w = tup (List.ofFn fun g => unary (publicMember g).toNat) :=
    (congrArg members (hA 3)).trans (hm state.verifierState hLen hDigits)
  let row (r : Fin 3) := (wireList (List.ofFn fun j => place (r,j)),initialKey r)
  have hPacked' : packed w = tup (List.ofFn fun r => tup [(row r).1,(row r).2]) := by
    change locations (tup [field 0 w,member w,field 1 w]) = _
    rw [hA 0,hMember',hA 1]
    have hAt := hl R publicMember incoming
    change locations (tup [a 0,tup (List.ofFn fun g => unary (publicMember g).toNat),a 1]) = _ at hAt
    rw [hAt]
    simp only [hPlace,row]
  have hRows' : currentRows w = packetRows place := by
    change addresses (packed w) = _
    rw [hPacked']
    simpa only [row,List.map_ofFn,Function.comp_def,packetRows] using ha (List.ofFn row)
  have hOrigins' : currentOrigins w = tup (List.ofFn fun r => (origin r).code) := by
    change origins (tup [tup [field 2 (field 0 w),field 1 (field 0 w)],member w,field 2 w]) = _
    rw [hMeta,hMeta,hMember',hA 2]
    exact ho R fallback publicMember
  have hPads' : store w = tup state.verifierState.pads := (congrArg pads (hA 3)).trans
    (hPd ![tup state.verifierState.pads,tup state.verifierState.controls])
  have hLiveKeys' : liveKeys w = nativePacketKeys (state.live place origin) := by
    change keys (tup [field 0 (field 0 w),field 3 (field 0 w),currentOrigins w,currentRows w,store w]) = _
    rw [hMeta,hMeta,hOrigins',hRows',hPads']
    have hOutput := hk origin place state.verifierState.pads (by simpa [NativeCCZKeyState.verifierState] using hSize)
    exact hOutput.trans (state.liveKeys_code place origin)
  change install (tup [packed w,liveKeys w]) = _
  rw [hPacked',hLiveKeys',nativePacketKeys,hI row (fun r => nativePacketKey (state.live place origin r))]
  rfl

end QSampVerif
