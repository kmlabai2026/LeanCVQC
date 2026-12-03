import Theorems.Lem_QSampVerif_ProtocolCCZTypedKeyState
import Theorems.Lem_QSampVerif_ProtocolTargetLiveCapacity

set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval TriorthogonalCCZ TrapCode UnaryTupleArithmetic

/-- Build live Section 11 resource packets with the addresses retained by
Section 10 and the final pads from its actual typed key store. -/
noncomputable def targetRetainedPackets {v ambient : ℕ} {roster : List Str}
    (place : Fin 3 × Fin (3*7^v) ↪ Fin ambient) (origins : Fin 3 → NativeRosterKeyOrigin v roster)
    (s : NativeCCZKeyState v) : List Str :=
  List.ofFn fun r => targetLivePacket (fun j => place (r,j)) (s.live place origins r)

/-- Attach the final retained mask to each original packet row. A
rejected Section 10 state remains rejected before any target gate. -/
theorem targetRetainedPackets_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} {roster : List Str} (place : Fin 3 × Fin (3*7^v) ↪ Fin ambient)
      (origins : Fin 3 → NativeRosterKeyOrigin v roster) (state : Option (NativeCCZKeyState v)),
      (∀ s ∈ state, s.pads.length = ambient) →
      f (tup [tup [unary (3*7^v),tup roster,tup (List.ofFn fun r => (origins r).code),packetRows place],
        encOpt (state.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState))]) =
        encOpt (state.map fun s => tup (targetRetainedPackets place origins s)) := by
  obtain ⟨load,hLoad,hl⟩ := nativePlacedCurrentKeys_polytime 3
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose row hRow hR using (fun j : Fin 3 => tupField_polytime j)
  let fieldAt (j : Fin 4) := field j ∘ pair 0
  have hFieldAt (j : Fin 4) : PolyTimeComputable (fieldAt j) := (hField j).comp (hPair 0)
  let pads := pair 0 ∘ pair 1
  have hPads : PolyTimeComputable pads := (hPair 0).comp (hPair 1)
  let fields := [fieldAt 0,fieldAt 1,fieldAt 2,fieldAt 3,pads]
  let keys (w : Str) := load (tup (fields.map fun fn => fn w))
  have hKeys : PolyTimeComputable keys := by
    apply hLoad.comp
    apply tuple_polytime fields
    intro fn hf
    simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hFieldAt _ | exact hPads
  let packet (r : Fin 3) (w : Str) := tup [row r (fieldAt 3 w),row r (keys w)]
  have hPacket (r : Fin 3) : PolyTimeComputable (packet r) :=
    ((hRow r).comp (hFieldAt 3)).tup2 ((hRow r).comp hKeys)
  let pack (w : Str) := tup ((List.ofFn packet).map fun fn => fn w)
  have hPack : PolyTimeComputable pack := by
    apply tuple_polytime (List.ofFn packet)
    intro fn hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
    exact hPacket i
  let step (w : Str) := true :: pack w
  have hStep : PolyTimeComputable step := (StringTransducers.prepend_polytime [true]).comp hPack
  obtain ⟨f,hf,hr⟩ := nativeVerifierStateBind_polytime hStep
  refine ⟨f,hf,?_⟩
  intro v ambient roster place origin state hLen
  let rows := packetRows place
  let a : Fin 4 → Str := ![unary (3*7^v),tup roster,tup (List.ofFn fun r => (origin r).code),rows]
  let context := tup (List.ofFn a)
  change f (tup [context,encOpt (state.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState))]) = _
  rw [hr]
  cases state with
  | none => rfl
  | some s =>
    let st := s.verifierState
    let b : Fin 2 → Str := ![context,st.code]
    let w := tup (List.ofFn b)
    have hAt (j : Fin 4) : fieldAt j w = a j := by
      change field j (pair 0 w) = _
      exact (congrArg (field j) (hP 0 b)).trans (hF j a)
    have hStore : pads w = tup st.pads := by
      change pair 0 (pair 1 w) = _
      rw [show pair 1 w = st.code from hP 1 b]
      exact hP 0 ![tup st.pads,tup st.controls]
    have hSt : st.pads.length = ambient := by
      simpa [st,NativeCCZKeyState.verifierState] using hLen s (by simp)
    have hLoad' : keys w = nativePacketKeys (s.live place origin) := by
      change load (tup [fieldAt 0 w,fieldAt 1 w,fieldAt 2 w,fieldAt 3 w,pads w]) = _
      rw [hAt,hAt,hAt,hAt,hStore]
      exact (hl origin place st.pads hSt).trans (s.liveKeys_code place origin)
    have hRows (r : Fin 3) : row r rows = wireList (List.ofFn fun j => place (r,j)) :=
      hR r (fun q => wireList (List.ofFn fun j => place (q,j)))
    have hOne (r : Fin 3) : packet r w = targetLivePacket (fun j => place (r,j)) (s.live place origin r) := by
      change tup [row r (fieldAt 3 w),row r (keys w)] = _
      rw [show fieldAt 3 w = rows from hAt 3,hRows,hLoad']
      rw [show row r (nativePacketKeys (s.live place origin)) = nativePacketKey (s.live place origin r) from
        hR r (fun q => nativePacketKey (s.live place origin q))]
      rfl
    change true :: tup ((List.ofFn packet).map fun fn => fn w) =
      true :: tup (targetRetainedPackets place origin s)
    simp only [targetRetainedPackets,List.map_ofFn,Function.comp_def,hOne]

end QSampVerif
