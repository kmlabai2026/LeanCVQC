import Theorems.Lem_QSampVerif_ProtocolNativeRosterKeyLookup
import Theorems.Lem_QSampVerif_NativePacketPadStore

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif

open QAlgorithms.Complexity TrapCode Distillation HonestSourceEval UnaryTupleArithmetic TriorthogonalCCZ

/-- An original preparation address identifies a particular terminal packet
of a complete small tree or a selected leaf of a large tree. -/
structure NativeRosterKeyOrigin (v : ℕ) (roster : List Str) where
  kind : PreparationTreeKind
  bank : List (Str × List Str)
  first : ℕ
  height : ℕ
  job : Fin roster.length
  row : Fin kind.logicalWires
  jobRecord : roster[job] = distillationKeyRecords bank
  fits : first + 4^height ≤ bank.length
  rows : ∀ leaf ∈ bank, kind.resourceRows v ≤ leaf.2.length
  digits : ∀ leaf ∈ bank, ∀ w ∈ leaf.2, w.length ≤ 2

def NativeRosterKeyOrigin.code {v : ℕ} {roster : List Str} (o : NativeRosterKeyOrigin v roster) : Str :=
  tup [o.kind.code,unary o.first,unary (4^o.height),unary o.job.val,unary o.row.val]

noncomputable def NativeRosterKeyOrigin.initial {v : ℕ} {roster : List Str}
    (o : NativeRosterKeyOrigin v roster) : Str :=
  nativePacketKey (nativePreparedPacketKeys o.kind v o.bank o.first o.height o.row)

private theorem nativePacketInitialKey_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} {roster : List Str} (o : NativeRosterKeyOrigin v roster),
      f (tup [unary (3*7^v),tup roster,o.code]) = o.initial := by
  obtain ⟨read,hRead,hReadAt⟩ := nativeRosterPacketKey_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  choose spec hSpec hS using (fun j : Fin 5 => tupField_polytime j)
  let item (j : Fin 5) := spec j ∘ field 2
  have hItem (j : Fin 5) : PolyTimeComputable (item j) := (hSpec j).comp (hField 2)
  let fields := [field 0,item 1,item 2,item 3,item 4,field 1]
  let args (w : Str) := tup (fields.map fun f => f w)
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime fields
    intro f hf
    simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hItem 1
    · exact hItem 2
    · exact hItem 3
    · exact hItem 4
    · exact hField 1
  refine ⟨fun w => read (tup [item 0 w,args w]),hRead.comp ((hItem 0).tup2 hArgs),?_⟩
  intro v roster o
  let a : Fin 3 → Str := ![unary (3*7^v),tup roster,o.code]
  let w := tup (List.ofFn a)
  let b : Fin 5 → Str := ![o.kind.code,unary o.first,unary (4^o.height),unary o.job.val,unary o.row.val]
  have hA (j : Fin 3) : field j w = a j := hF j a
  have hI (j : Fin 5) : item j w = b j :=
    (congrArg (spec j) (hA 2)).trans (hS j b)
  change read (tup [item 0 w,tup [field 0 w,item 1 w,item 2 w,item 3 w,item 4 w,field 1 w]]) = _
  rw [hI,hI,hI,hI,hI,hA,hA]
  exact hReadAt o.kind v roster o.bank o.first o.height o.job o.row o.jobRecord o.fits o.rows o.digits

/-- Recover the actual live keys at the physical row addresses of a native
group, using the accepted preparation record at every as-yet unwritten row. -/
theorem nativeCurrentPacketKeys_polytime (roles : ℕ) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} {roster : List Str} (origins : Fin roles → NativeRosterKeyOrigin v roster)
      (indices : Fin roles → ℕ) (store : List Str), (∀ r, indices r < store.length) →
      f (tup [unary (3*7^v),tup roster,tup (List.ofFn fun r => (origins r).code),
        tup (List.ofFn fun r => unary (indices r)),tup store]) =
        tup (List.ofFn fun r => if (store[indices r]?.getD []).isEmpty
          then (origins r).initial else store[indices r]?.getD []) := by
  obtain ⟨initial,hInitial,hInitialAt⟩ := nativePacketInitialKey_polytime
  obtain ⟨read,hRead,hReadAt⟩ := nativePadStoreRead_polytime roles
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose row hRow hR using (fun r : Fin roles => tupField_polytime r)
  let fallback (r : Fin roles) (w : Str) := initial (tup [field 0 w,field 1 w,row r (field 2 w)])
  have hFallback (r : Fin roles) : PolyTimeComputable (fallback r) := by
    apply hInitial.comp
    apply tuple_polytime [field 0,field 1,row r ∘ field 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact (hRow r).comp (hField 2)
  let all (w : Str) := tup (List.ofFn fun r => fallback r w)
  have hAll : PolyTimeComputable all := by
    have h := tuple_polytime (List.ofFn fallback) (fun f hf => by
      obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hf
      exact hFallback r)
    simpa only [all,List.map_ofFn,Function.comp_def] using h
  refine ⟨fun w => read (tup [field 3 w,all w,field 4 w]),hRead.comp (tuple_polytime [field 3,all,field 4] ?_),?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 3
    · exact hAll
    · exact hField 4
  intro v roster origins indices store hFit
  let o := tup (List.ofFn fun r => (origins r).code)
  let a : Fin 5 → Str := ![unary (3*7^v),tup roster,o,tup (List.ofFn fun r => unary (indices r)),tup store]
  let w := tup (List.ofFn a)
  have hA (j : Fin 5) : field j w = a j := hF j a
  have hV (r : Fin roles) : fallback r w = (origins r).initial := by
    have hI : row r (field 2 w) = (origins r).code :=
      (congrArg (row r) (hA 2)).trans (hR r (fun j => (origins j).code))
    change initial (tup [field 0 w,field 1 w,row r (field 2 w)]) = _
    rw [hA,hA,hI]
    exact hInitialAt (origins r)
  have hAll' : all w = tup (List.ofFn fun r => (origins r).initial) := by
    simp only [all,hV]
  change read (tup [field 3 w,all w,field 4 w]) = _
  rw [hA,hAll',hA]
  exact hReadAt indices (fun r => (origins r).initial) store hFit

end QSampVerif
