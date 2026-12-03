import Theorems.Lem_QSampVerif_ProtocolNativePlacedPacketKeys
import Theorems.Lem_QSampVerif_ProtocolCCZVerifierState

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

def cczPlacedKeyContext {v reads writes ambient : ℕ} {roster : List Str}
    (read : Fin reads × Fin (3*7^v) ↪ Fin ambient) (readOrigin : Fin reads → NativeRosterKeyOrigin v roster)
    (write : Fin writes × Fin (3*7^v) ↪ Fin ambient) (writeOrigin : Fin writes → NativeRosterKeyOrigin v roster) : Str :=
  tup [packetRows read,tup (List.ofFn fun r => (readOrigin r).code),
    packetRows write,tup (List.ofFn fun r => (writeOrigin r).code)]

noncomputable def cczLiveKeys {v roles ambient : ℕ} {roster : List Str}
    (state : NativeCCZVerifierState) (place : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (origin : Fin roles → NativeRosterKeyOrigin v roster) (r : Fin roles) : Str :=
  let old := (state.pads[packetKeyAddress place (by positivity) r]?.getD [])
  if old.isEmpty then (origin r).initial else old

/-- Read both the measured keys and the current recipient keys. The
controlled CNOT uses the latter when it installs Bell frames and the
Pauli correction on the separate third live packet. -/
theorem nativeCCZReadKeyGroups_polytime (reads writes : ℕ) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} {roster : List Str}
      (read : Fin reads × Fin (3*7^v) ↪ Fin ambient) (readOrigin : Fin reads → NativeRosterKeyOrigin v roster)
      (write : Fin writes × Fin (3*7^v) ↪ Fin ambient) (writeOrigin : Fin writes → NativeRosterKeyOrigin v roster)
      (state : NativeCCZVerifierState) (context : Str), state.pads.length = ambient →
      f (tup [unary (3*7^v),tup roster,cczPlacedKeyContext read readOrigin write writeOrigin,context,state.code]) =
        tup [context,tup (List.ofFn (cczLiveKeys state read readOrigin)),
          tup (List.ofFn (cczLiveKeys state write writeOrigin))] := by
  obtain ⟨loadRead,hLoadRead,hr⟩ := nativePlacedCurrentKeys_polytime reads
  obtain ⟨loadWrite,hLoadWrite,hw⟩ := nativePlacedCurrentKeys_polytime writes
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose row hRow hR using (fun j : Fin 4 => tupField_polytime j)
  obtain ⟨pads,hPads,hp⟩ := tupField_polytime (0 : Fin 2)
  let group (j : Fin 4) := row j ∘ field 2
  have hGroup (j : Fin 4) : PolyTimeComputable (group j) := (hRow j).comp (hField 2)
  let store := pads ∘ field 4
  have hStore : PolyTimeComputable store := hPads.comp (hField 4)
  let input (rows ids : Fin 4) (w : Str) := tup [field 0 w,field 1 w,group ids w,group rows w,store w]
  have hInput (rows ids : Fin 4) : PolyTimeComputable (input rows ids) := by
    apply tuple_polytime [field 0,field 1,group ids,group rows,store]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hGroup ids
    · exact hGroup rows
    · exact hStore
  let measured := loadRead ∘ input 0 1
  let targets := loadWrite ∘ input 2 3
  have hMeasured : PolyTimeComputable measured := hLoadRead.comp (hInput 0 1)
  have hTargets : PolyTimeComputable targets := hLoadWrite.comp (hInput 2 3)
  refine ⟨fun w => tup [field 3 w,measured w,targets w],tuple_polytime [field 3,measured,targets] ?_,?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 3
    · exact hMeasured
    · exact hTargets
  intro v ambient roster read readOrigin write writeOrigin state context hLen
  let placed := cczPlacedKeyContext read readOrigin write writeOrigin
  let a : Fin 5 → Str := ![unary (3*7^v),tup roster,placed,context,state.code]
  let w := tup (List.ofFn a)
  let b : Fin 4 → Str := ![packetRows read,tup (List.ofFn fun r => (readOrigin r).code),
    packetRows write,tup (List.ofFn fun r => (writeOrigin r).code)]
  have hA (j : Fin 5) : field j w = a j := hF j a
  have hB (j : Fin 4) : group j w = b j := (congrArg (row j) (hA 2)).trans (hR j b)
  have hStore' : store w = tup state.pads := (congrArg pads (hA 4)).trans (hp ![tup state.pads,tup state.controls])
  have hIn (rows ids : Fin 4) : input rows ids w = tup [unary (3*7^v),tup roster,b ids,b rows,tup state.pads] := by
    change tup [field 0 w,field 1 w,group ids w,group rows w,store w] = _
    rw [hA,hA,hB,hB,hStore']
    rfl
  have hMeasured' : measured w = tup (List.ofFn (cczLiveKeys state read readOrigin)) :=
    (congrArg loadRead (hIn 0 1)).trans (hr readOrigin read state.pads hLen)
  have hTargets' : targets w = tup (List.ofFn (cczLiveKeys state write writeOrigin)) :=
    (congrArg loadWrite (hIn 2 3)).trans (hw writeOrigin write state.pads hLen)
  change tup [field 3 w,measured w,targets w] = _
  rw [show field 3 w = context from hA 3,hMeasured',hTargets']

/-- An authenticated use reply is committed at the same actual physical
recipients whose keys were used to compute the proposed update. -/
theorem nativeCCZApplyUsePatch_polytime {reads writes : ℕ} {check : Str → Str}
    (hCheck : PolyTimeComputable check) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} {roster : List Str}
      (read : Fin reads × Fin (3*7^v) ↪ Fin ambient) (readOrigin : Fin reads → NativeRosterKeyOrigin v roster)
      (write : Fin writes × Fin (3*7^v) ↪ Fin ambient) (writeOrigin : Fin writes → NativeRosterKeyOrigin v roster)
      (state : NativeCCZVerifierState) (context : Str) (patch : Option (Fin writes → Str)), state.pads.length = ambient →
      check (tup [context,tup (List.ofFn (cczLiveKeys state read readOrigin)),
          tup (List.ofFn (cczLiveKeys state write writeOrigin))]) = encOpt (patch.map (tup ∘ List.ofFn)) →
      f (tup [unary (3*7^v),tup roster,cczPlacedKeyContext read readOrigin write writeOrigin,context,state.code]) =
        encOpt (patch.map fun keys => ({state with
          pads := nativePadStoreWrite (packetKeyAddress write (by positivity)) keys state.pads}).code) := by
  obtain ⟨load,hLoad,hLoadAt⟩ := nativeCCZReadKeyGroups_polytime reads writes
  obtain ⟨update,hUpdate,hUpdateAt⟩ := nativeCCZCommitPads_polytime writes
  obtain ⟨indices,hIndices,hi⟩ := packetKeyAddresses_polytime writes
  obtain ⟨placed,hPlaced,hp⟩ := tupField_polytime (2 : Fin 5)
  obtain ⟨rows,hRows,hr⟩ := tupField_polytime (2 : Fin 4)
  obtain ⟨state,hState,hs⟩ := tupField_polytime (4 : Fin 5)
  let addr := indices ∘ rows ∘ placed
  have hAddr : PolyTimeComputable addr := hIndices.comp (hRows.comp hPlaced)
  let result := check ∘ load
  have hResult : PolyTimeComputable result := hCheck.comp hLoad
  refine ⟨fun w => update (tup [addr w,result w,state w]),hUpdate.comp (tuple_polytime [addr,result,state] ?_),?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hAddr
    · exact hResult
    · exact hState
  intro v ambient roster read readOrigin write writeOrigin s context patch hLen hAt
  let con := cczPlacedKeyContext read readOrigin write writeOrigin
  let a : Fin 5 → Str := ![unary (3*7^v),tup roster,con,context,s.code]
  let w := tup (List.ofFn a)
  let first := packetKeyAddress write (by positivity)
  have hState' : state w = s.code := hs a
  have hPlaced' : placed w = con := hp a
  have hRows' : rows (placed w) = packetRows write := (congrArg rows hPlaced').trans
    (hr ![packetRows read,tup (List.ofFn fun r => (readOrigin r).code),packetRows write,tup (List.ofFn fun r => (writeOrigin r).code)])
  have hAddr' : addr w = tup (List.ofFn fun r => unary (first r)) :=
    (congrArg indices hRows').trans (hi write (by positivity))
  have hResult' : result w = encOpt (patch.map (tup ∘ List.ofFn)) :=
    (congrArg check (hLoadAt read readOrigin write writeOrigin s context hLen)).trans hAt
  change update (tup [addr w,result w,state w]) = _
  rw [hAddr',hResult',hState']
  exact hUpdateAt first patch s (by intro r; rw [hLen]; exact (write (r,⟨0,by positivity⟩)).isLt)

/-- An authenticated direct reply records a control without changing the
rest of the private state. A preceding physical CNOT uses its own pad patch. -/
theorem nativeCCZApplyControlPatch_polytime {reads : ℕ} {check : Str → Str}
    (hCheck : PolyTimeComputable check) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} {roster : List Str}
      (read : Fin reads × Fin (3*7^v) ↪ Fin ambient) (readOrigin : Fin reads → NativeRosterKeyOrigin v roster)
      (retired : Fin 0 × Fin (3*7^v) ↪ Fin ambient) (noWrites : Fin 0 → NativeRosterKeyOrigin v roster)
      (s : NativeCCZVerifierState) (context : Str) (cell : ℕ) (control : Option Str), s.pads.length = ambient →
      cell < s.controls.length →
      check (tup [context,tup (List.ofFn (cczLiveKeys s read readOrigin))]) = encOpt control →
      f (tup [unary (3*7^v),tup roster,cczPlacedKeyContext read readOrigin retired noWrites,context,s.code,unary cell]) =
        encOpt (control.map fun bits => ({s with controls := s.controls.set cell bits}).code) := by
  obtain ⟨load,hLoad,hLoadAt⟩ := nativeCCZReadKeyGroups_polytime reads 0
  obtain ⟨commit,hCommit,hc⟩ := nativeCCZCommitControl_polytime
  choose field hField hF using (fun j : Fin 6 => tupField_polytime j)
  choose part hPart hp using (fun j : Fin 3 => tupField_polytime j)
  let cells (w : Str) := load (tup [field 0 w,field 1 w,field 2 w,field 3 w,field 4 w])
  have hCells : PolyTimeComputable cells := by
    apply hLoad.comp
    apply tuple_polytime [field 0,field 1,field 2,field 3,field 4]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> exact hField _
  let result (w : Str) := check (tup [part 0 (cells w),part 1 (cells w)])
  have hResult : PolyTimeComputable result := hCheck.comp (((hPart 0).comp hCells).tup2 ((hPart 1).comp hCells))
  refine ⟨fun w => commit (tup [field 5 w,result w,field 4 w]),hCommit.comp (tuple_polytime [field 5,result,field 4] ?_),?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 5
    · exact hResult
    · exact hField 4
  intro v ambient roster read readOrigin retired noWrites s context cell control hLen hCell hAt
  let con := cczPlacedKeyContext read readOrigin retired noWrites
  let a : Fin 6 → Str := ![unary (3*7^v),tup roster,con,context,s.code,unary cell]
  let w := tup (List.ofFn a)
  let keys := tup (List.ofFn (cczLiveKeys s read readOrigin))
  let empty := tup (List.ofFn (cczLiveKeys s retired noWrites))
  have hA (j : Fin 6) : field j w = a j := hF j a
  have hCells' : cells w = tup [context,keys,empty] := by
    change load (tup [field 0 w,field 1 w,field 2 w,field 3 w,field 4 w]) = _
    rw [hA,hA,hA,hA,hA]
    exact hLoadAt read readOrigin retired noWrites s context hLen
  have hResult' : result w = encOpt control := by
    change check (tup [part 0 (cells w),part 1 (cells w)]) = _
    rw [hCells',show part 0 (tup [context,keys,empty]) = context from hp 0 ![context,keys,empty],
      show part 1 (tup [context,keys,empty]) = keys from hp 1 ![context,keys,empty]]
    exact hAt
  change commit (tup [field 5 w,result w,field 4 w]) = _
  rw [show field 5 w = unary cell from hA 5,hResult',show field 4 w = s.code from hA 4]
  exact hc cell control s hCell

end QSampVerif.TriorthogonalCCZ
