import Theorems.Lem_QSampVerif_ProtocolNativeCurrentPacketKeys
import Theorems.Lem_QSampVerif_TriorthogonalNativePacketRows

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The physical key store uses the first actual wire from each placed
packet row. The same row table is passed to the native evaluator. -/
def packetKeyAddress {roles n ambient : ℕ} (place : Fin roles × Fin n ↪ Fin ambient)
    (width : 0 < n) (r : Fin roles) : ℕ := (place (r,⟨0,width⟩)).val

theorem packetKeyAddress_injective {roles n ambient : ℕ} (place : Fin roles × Fin n ↪ Fin ambient) (width : 0 < n) :
    Function.Injective (packetKeyAddress place width) := by
  intro i j h
  exact congrArg Prod.fst (place.injective (Fin.ext h))

theorem packetKeyAddresses_polytime (roles : ℕ) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (place : Fin roles × Fin n ↪ Fin ambient) (width : 0 < n),
      f (packetRows place) = tup (List.ofFn fun r => unary (packetKeyAddress place width r)) := by
  choose row hRow hr using (fun r : Fin roles => tupField_polytime r)
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let addr (r : Fin roles) (w : Str) := lookup (tup [zero w,row r w])
  have hAddr (r : Fin roles) : PolyTimeComputable (addr r) := hLookup.comp (hZero.tup2 (hRow r))
  refine ⟨fun w => tup ((List.ofFn addr).map fun f => f w),tuple_polytime (List.ofFn addr) ?_,?_⟩
  · intro f hf'
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hf'
    exact hAddr r
  intro n ambient p width
  let w := packetRows p
  let rowAt (r : Fin roles) := List.ofFn fun j : Fin n => p (r,j)
  have hAt (r : Fin roles) : addr r w = unary (packetKeyAddress p width r) := by
    have hRow' : row r w = wireList (rowAt r) := hr r (fun j => wireList (rowAt j))
    have hZero' : zero w = unary 0 := by simp [zero,StringTransducers.rewriteBits,unary]
    change lookup (tup [zero w,row r w]) = _
    rw [hZero',hRow']
    change lookup (tup [unary 0,tup ((rowAt r).map fun x => unary x.val)]) = _
    rw [hl _ _ (by simpa [rowAt] using width),List.getElem_map,List.getElem_ofFn]
    rfl
  change tup ((List.ofFn addr).map fun f => f w) = _
  simp only [List.map_ofFn,Function.comp_def,hAt]

/-- Read the masks for a placed packet chart, using its original accepted
records when no prior round has updated a physical packet. -/
theorem nativePlacedCurrentKeys_polytime (roles : ℕ) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} {roster : List Str} (origins : Fin roles → NativeRosterKeyOrigin v roster)
      (place : Fin roles × Fin (3*7^v) ↪ Fin ambient) (store : List Str), store.length = ambient →
      let first := packetKeyAddress place (by positivity)
      f (tup [unary (3*7^v),tup roster,tup (List.ofFn fun r => (origins r).code),packetRows place,tup store]) =
        tup (List.ofFn fun r => if (store[first r]?.getD []).isEmpty
          then (origins r).initial else store[first r]?.getD []) := by
  obtain ⟨indices,hIndices,hi⟩ := packetKeyAddresses_polytime roles
  obtain ⟨read,hRead,hr⟩ := nativeCurrentPacketKeys_polytime roles
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let addr := indices ∘ field 3
  have hAddr : PolyTimeComputable addr := hIndices.comp (hField 3)
  refine ⟨fun w => read (tup [field 0 w,field 1 w,field 2 w,addr w,field 4 w]),
    hRead.comp (tuple_polytime [field 0,field 1,field 2,addr,field 4] ?_),?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hField 2
    · exact hAddr
    · exact hField 4
  intro v ambient roster origins place store hLen first
  let a : Fin 5 → Str := ![unary (3*7^v),tup roster,tup (List.ofFn fun r => (origins r).code),packetRows place,tup store]
  let w := tup (List.ofFn a)
  have hA (j : Fin 5) : field j w = a j := hF j a
  have hAddr' : addr w = tup (List.ofFn fun r => unary (first r)) :=
    (congrArg indices (hA 3)).trans (hi place (by positivity))
  change read (tup [field 0 w,field 1 w,field 2 w,addr w,field 4 w]) = _
  rw [hA,hA,hA,hA,hAddr']
  exact hr origins first store (by
    intro r
    rw [hLen]
    exact (place (r,⟨0,by positivity⟩)).isLt)

end QSampVerif.TriorthogonalCCZ
