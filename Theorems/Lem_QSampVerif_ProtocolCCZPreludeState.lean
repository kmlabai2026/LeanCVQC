import Theorems.Lem_QSampVerif_ProtocolCCZUsePreludeKeys
import Theorems.Lem_QSampVerif_ProtocolCCZUseStatePatch

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity TrapCode PauliBinary HonestSourceEval UnaryTupleArithmetic

/-- Before the first Bell read and the first direct read, propagate the
unconditional CNOT masks at the same physical rows as the public command. -/
theorem nativeCCZUsePreludeState_polytime (s : Fin 10) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} {roster : List Str} {writes : ℕ}
      (read : Fin (cczUseReadRoleCount s) × Fin (3*7^v) ↪ Fin ambient)
      (origin : Fin (cczUseReadRoleCount s) → NativeRosterKeyOrigin v roster)
      (write : Fin writes × Fin (3*7^v) ↪ Fin ambient) (writeOrigin : Fin writes → NativeRosterKeyOrigin v roster)
      (state : NativeCCZVerifierState) (context : Str) (keys : RegisterKeys v (cczUseReadRoleCount s)),
      state.pads.length = ambient →
      (∀ r, cczLiveKeys state read origin r = nativePacketKey (keys r)) →
      let result := nativePadStoreWrite (packetKeyAddress read (by positivity))
        (fun r => nativePacketKey (runAddressedCnotKeys id (cczUsePreludeKeyWord s) keys r)) state.pads
      f (tup [unary (3*7^v),tup roster,cczPlacedKeyContext read origin write writeOrigin,context,state.code]) =
        encOpt (some ({state with pads := result}).code) := by
  obtain ⟨transport,hTransport,ht⟩ := nativeCCZUsePreludeKeys_polytime s
  choose part hPart hp using (fun j : Fin 3 => tupField_polytime j)
  let check (w : Str) := true :: transport (tup [part 0 w,part 1 w])
  have hCheck : PolyTimeComputable check := (StringTransducers.prepend_polytime [true]).comp
    (hTransport.comp ((hPart 0).tup2 (hPart 1)))
  obtain ⟨run,hRun,hr⟩ := nativeCCZApplyUsePatch_polytime (reads := cczUseReadRoleCount s)
    (writes := cczUseReadRoleCount s) hCheck
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose cell hCell hc using (fun j : Fin 4 => tupField_polytime j)
  let roles (j : Fin 4) := cell j ∘ field 2
  have hRoles (j : Fin 4) : PolyTimeComputable (roles j) := (hCell j).comp (hField 2)
  let same (w : Str) := tup [roles 0 w,roles 1 w,roles 0 w,roles 1 w]
  have hSame : PolyTimeComputable same := by
    apply tuple_polytime [roles 0,roles 1,roles 0,roles 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> exact hRoles _
  refine ⟨fun w => run (tup [field 0 w,field 1 w,same w,field 0 w,field 4 w]),hRun.comp
    (tuple_polytime [field 0,field 1,same,field 0,field 4] ?_),?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hSame
    · exact hField 0
    · exact hField 4
  intro v ambient roster writes read origin write writeOrigin state context keys hLen hKeys result
  let before := tup (List.ofFn (cczLiveKeys state read origin))
  let after (r : Fin (cczUseReadRoleCount s)) := nativePacketKey (runAddressedCnotKeys id (cczUsePreludeKeyWord s) keys r)
  let con := cczPlacedKeyContext read origin write writeOrigin
  let a : Fin 5 → Str := ![unary (3*7^v),tup roster,con,context,state.code]
  let w := tup (List.ofFn a)
  let b : Fin 4 → Str := ![packetRows read,tup (List.ofFn fun r => (origin r).code),
    packetRows write,tup (List.ofFn fun r => (writeOrigin r).code)]
  have hA (j : Fin 5) : field j w = a j := hF j a
  have hB (j : Fin 4) : roles j w = b j := (congrArg (cell j) (hA 2)).trans (hc j b)
  have hSame' : same w = cczPlacedKeyContext read origin read origin := by
    change tup [roles 0 w,roles 1 w,roles 0 w,roles 1 w] = _
    rw [show roles 0 w = b 0 from hB 0,show roles 1 w = b 1 from hB 1]
    rfl
  have hLive : before = nativePacketKeys keys := by
    change tup (List.ofFn (cczLiveKeys state read origin)) = _
    exact congrArg (tup ∘ List.ofFn) (funext hKeys)
  have hAt : check (tup [unary (3*7^v),before,before]) = encOpt ((some after).map (tup ∘ List.ofFn)) := by
    change true :: transport (tup [part 0 (tup [unary (3*7^v),before,before]),part 1 (tup [unary (3*7^v),before,before])]) = _
    rw [show part 0 (tup [unary (3*7^v),before,before]) = unary (3*7^v) from hp 0 ![unary (3*7^v),before,before],
      show part 1 (tup [unary (3*7^v),before,before]) = before from hp 1 ![unary (3*7^v),before,before],hLive,ht]
    rfl
  change run (tup [field 0 w,field 1 w,same w,field 0 w,field 4 w]) = _
  rw [show field 0 w = unary (3*7^v) from hA 0,show field 1 w = tup roster from hA 1,hSame',
    show field 4 w = state.code from hA 4]
  exact hr read origin read origin state (unary (3*7^v)) (some after) hLen hAt

end QSampVerif.TriorthogonalCCZ
