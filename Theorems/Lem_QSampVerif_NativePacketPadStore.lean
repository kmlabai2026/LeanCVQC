import Theorems.Lem_QSampVerif_FramedListUpdate
import Theorems.Lem_QSampVerif_UnaryTupleLookup
import Theorems.Lem_QSampVerif_HonestSourceEvalBounds
import Theorems.Lem_QSampVerif_NativeDistillationReportAssembly

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Store a private key at the original first physical wire of its packet.
The rest of the address chart stays in the public placement record. -/
def nativePadSlotsWrite {K : Type*} {roles : ℕ} (indices : Fin roles → ℕ) (keys : Fin roles → K)
    (table : List K) : List K :=
  (List.finRange roles).foldl (fun state r => state.set (indices r) (keys r)) table

private theorem nativePadStoreFold_length {K : Type*} {roles : ℕ} (rs : List (Fin roles)) (indices : Fin roles → ℕ)
    (keys : Fin roles → K) (table : List K) :
    (rs.foldl (fun state r => state.set (indices r) (keys r)) table).length = table.length := by
  induction rs generalizing table with
  | nil => rfl
  | cons r rs ih => rw [List.foldl_cons,ih,List.length_set]

private theorem nativePadStoreWrite_apply {K : Type*} {roles : ℕ} (rs : List (Fin roles)) (indices : Fin roles → ℕ)
    (keys : Fin roles → K) (table : List K) (i : ℕ) (hi : i < table.length)
    (hMiss : ∀ r ∈ rs, indices r ≠ i) :
    (rs.foldl (fun state r => state.set (indices r) (keys r)) table)[i]'(by rwa [nativePadStoreFold_length]) = table[i] := by
  induction rs generalizing table with
  | nil => rfl
  | cons r rs ih =>
    let updated := table.set (indices r) (keys r)
    have hI : i < updated.length := by simpa [updated] using hi
    have ht := ih updated hI (fun r hr => hMiss r (List.mem_cons_of_mem _ hr))
    change (rs.foldl (fun state r => state.set (indices r) (keys r)) updated)[i]'(by
      rwa [nativePadStoreFold_length]) = table[i]
    rw [ht]
    exact List.getElem_set_ne (hMiss r List.mem_cons_self) hI

theorem nativePadSlotsWrite_retains {K : Type*} {roles : ℕ} (indices : Fin roles → ℕ) (keys : Fin roles → K)
    (table : List K) (i : ℕ) (hi : i < table.length) (hMiss : ∀ r, indices r ≠ i) :
    (nativePadSlotsWrite indices keys table)[i]'(by rwa [nativePadSlotsWrite,nativePadStoreFold_length]) = table[i] :=
  nativePadStoreWrite_apply _ indices keys table i hi (fun r _ => hMiss r)

private theorem nativePadStoreFold_target {K : Type*} {roles : ℕ} (rs : List (Fin roles)) (hN : rs.Nodup)
    (indices : Fin roles → ℕ) (hDistinct : Function.Injective indices) (keys : Fin roles → K)
    (table : List K) (r : Fin roles) (hMem : r ∈ rs) (hi : indices r < table.length) :
    (rs.foldl (fun state r => state.set (indices r) (keys r)) table)[indices r]'(by
      rwa [nativePadStoreFold_length]) = keys r := by
  induction rs generalizing table with
  | nil => exact (List.not_mem_nil hMem).elim
  | cons j rs ih =>
    let updated := table.set (indices j) (keys j)
    have hI : indices r < updated.length := by simpa [updated] using hi
    change (rs.foldl (fun state r => state.set (indices r) (keys r)) updated)[indices r]'(by
      rwa [nativePadStoreFold_length]) = _
    rcases List.mem_cons.mp hMem with rfl | hRest
    · have hMiss (k : Fin roles) (hk : k ∈ rs) : indices k ≠ indices r :=
        fun h => (List.nodup_cons.mp hN).1 (hDistinct h ▸ hk)
      exact (nativePadStoreWrite_apply rs indices keys updated _ hI hMiss).trans (List.getElem_set_self hI)
    · exact ih (List.nodup_cons.mp hN).2 updated hRest hI

theorem nativePadSlotsWrite_read {K : Type*} {roles : ℕ} (indices : Fin roles → ℕ) (hDistinct : Function.Injective indices)
    (keys : Fin roles → K) (table : List K) (r : Fin roles) (hi : indices r < table.length) :
    (nativePadSlotsWrite indices keys table)[indices r]'(by rwa [nativePadSlotsWrite,nativePadStoreFold_length]) = keys r :=
  nativePadStoreFold_target _ (List.nodup_finRange roles) indices hDistinct keys table r (List.mem_finRange r) hi

def nativePadStoreWrite {roles : ℕ} (indices : Fin roles → ℕ) (keys : Fin roles → Str)
    (table : List Str) : List Str := nativePadSlotsWrite indices keys table

theorem nativePadStoreWrite_retains {roles : ℕ} (indices : Fin roles → ℕ) (keys : Fin roles → Str)
    (table : List Str) (i : ℕ) (hi : i < table.length) (hMiss : ∀ r, indices r ≠ i) :
    (nativePadStoreWrite indices keys table)[i]'(by rwa [nativePadStoreWrite,nativePadSlotsWrite,nativePadStoreFold_length]) = table[i] :=
  nativePadSlotsWrite_retains indices keys table i hi hMiss

theorem nativePadStoreWrite_read {roles : ℕ} (indices : Fin roles → ℕ) (hDistinct : Function.Injective indices)
    (keys : Fin roles → Str) (table : List Str) (r : Fin roles) (hi : indices r < table.length) :
    (nativePadStoreWrite indices keys table)[indices r]'(by
      rwa [nativePadStoreWrite,nativePadSlotsWrite,nativePadStoreFold_length]) = keys r :=
  nativePadSlotsWrite_read indices hDistinct keys table r hi

/-- Write a fixed physical packet group into the private key table. This
updates the same framed table used by later actual replies. -/
theorem nativePadStoreWrite_polytime (roles : ℕ) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (indices : Fin roles → ℕ) (keys : Fin roles → Str) (table : List Str),
      (∀ r, indices r < table.length) →
      f (tup [tup (List.ofFn fun r => unary (indices r)),tup (List.ofFn keys),tup table]) =
        tup (nativePadStoreWrite indices keys table) := by
  obtain ⟨set,hSet,hs⟩ := framedListSet_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  choose select hSelect hS using (fun r : Fin roles => tupField_polytime r)
  let headWriters (r : Fin roles) (w : Str) := set (tup [field 2 w,select r (field 0 w),select r (field 1 w)])
  have hHead (r : Fin roles) : PolyTimeComputable (headWriters r) := by
    apply hSet.comp
    apply tuple_polytime [field 2,select r ∘ field 0,select r ∘ field 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 2
    · exact (hSelect r).comp (hField 0)
    · exact (hSelect r).comp (hField 1)
  have hOne (r : Fin roles) (indices : Fin roles → ℕ) (keys : Fin roles → Str) (table : List Str)
      (hi : indices r < table.length) :
      headWriters r (tup [tup (List.ofFn fun r => unary (indices r)),tup (List.ofFn keys),tup table]) =
        tup (table.set (indices r) (keys r)) := by
    let a : Fin 3 → Str := ![tup (List.ofFn fun r => unary (indices r)),tup (List.ofFn keys),tup table]
    let w := tup (List.ofFn a)
    have h0 : select r (field 0 w) = unary (indices r) :=
      (congrArg (select r) (hF 0 a)).trans (hS r (fun j => unary (indices j)))
    have h1 : select r (field 1 w) = keys r := (congrArg (select r) (hF 1 a)).trans (hS r keys)
    change set (tup [field 2 w,select r (field 0 w),select r (field 1 w)]) = _
    rw [show field 2 w = tup table from hF 2 a,h0,h1,hs _ _ _ hi]
  have hWrite (rs : List (Fin roles)) : ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (indices : Fin roles → ℕ) (keys : Fin roles → Str) (table : List Str),
        (∀ r, indices r < table.length) →
        f (tup [tup (List.ofFn fun r => unary (indices r)),tup (List.ofFn keys),tup table]) =
          tup (rs.foldl (fun state r => state.set (indices r) (keys r)) table) := by
    induction rs with
    | nil =>
      refine ⟨field 2,hField 2,?_⟩
      intro indices keys table _
      exact hF 2 ![tup (List.ofFn fun r => unary (indices r)),tup (List.ofFn keys),tup table]
    | cons r rs ih =>
      obtain ⟨rest,hRest,hr⟩ := ih
      let args (w : Str) := tup [field 0 w,field 1 w,headWriters r w]
      have hArgs : PolyTimeComputable args := by
        apply tuple_polytime [field 0,field 1,headWriters r]
        intro f hf
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
        rcases hf with rfl | rfl | rfl
        · exact hField 0
        · exact hField 1
        · exact hHead r
      refine ⟨rest ∘ args,hRest.comp hArgs,?_⟩
      intro indices keys table hi
      let a : Fin 3 → Str := ![tup (List.ofFn fun r => unary (indices r)),tup (List.ofFn keys),tup table]
      let w := tup (List.ofFn a)
      change rest (tup [field 0 w,field 1 w,headWriters r w]) = _
      rw [show field 0 w = a 0 from hF 0 a,show field 1 w = a 1 from hF 1 a,
        show headWriters r w = tup (table.set (indices r) (keys r)) from hOne r indices keys table (hi r)]
      exact hr indices keys (table.set (indices r) (keys r)) (by simpa using hi)
  exact hWrite (List.finRange roles)

/-- Original packet addresses serve as the keys for sparse verifier state.
An empty entry still uses the original key from its preparation record. -/
theorem nativePadStoreRead_polytime (roles : ℕ) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (indices : Fin roles → ℕ) (initial : Fin roles → Str) (table : List Str),
      (∀ r, indices r < table.length) →
      f (tup [tup (List.ofFn fun r => unary (indices r)),tup (List.ofFn initial),tup table]) =
        tup (List.ofFn fun r => if (table[indices r]?.getD []).isEmpty then initial r else table[indices r]?.getD []) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨select,hSelect,hs⟩ := ifLt (argument (0 : Fin 1)) (constant 1) (constant 0) (constant 1)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  choose atRole hRole hR using (fun r : Fin roles => tupField_polytime r)
  let current (r : Fin roles) (w : Str) := lookup (tup [atRole r (field 0 w),field 2 w])
  have hCurrent (r : Fin roles) : PolyTimeComputable (current r) :=
    hLookup.comp (((hRole r).comp (hField 0)).tup2 (hField 2))
  let index (r : Fin roles) (w : Str) := select (selfDelim (unary (current r w).length))
  have hIndex (r : Fin roles) : PolyTimeComputable (index r) := hSelect.comp
    (StringTransducers.selfDelim_polytime.comp (unaryLength_polytime.comp (hCurrent r)))
  let read (r : Fin roles) (w : Str) := lookup (tup [index r w,tup [atRole r (field 1 w),current r w]])
  have hRead (r : Fin roles) : PolyTimeComputable (read r) := hLookup.comp
    ((hIndex r).tup2 (((hRole r).comp (hField 1)).tup2 (hCurrent r)))
  refine ⟨fun w => tup ((List.ofFn read).map fun f => f w),tuple_polytime (List.ofFn read) ?_,?_⟩
  · intro f hf
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hf
    exact hRead r
  intro indices initial table hIn
  let a : Fin 3 → Str := ![tup (List.ofFn fun r => unary (indices r)),tup (List.ofFn initial),tup table]
  let w := tup (List.ofFn a)
  have hA (j : Fin 3) : field j w = a j := hF j a
  have hAt (r : Fin roles) : read r w =
      (if (table[indices r]?.getD []).isEmpty then initial r else table[indices r]?.getD []) := by
    have hOld : atRole r (field 1 w) = initial r := (congrArg (atRole r) (hA 1)).trans (hR r initial)
    have hAddr : atRole r (field 0 w) = unary (indices r) :=
      (congrArg (atRole r) (hA 0)).trans (hR r (fun j => unary (indices j)))
    let value := table[indices r]'(hIn r)
    have hNow : current r w = value := by
      change lookup (tup [atRole r (field 0 w),field 2 w]) = _
      rw [hAddr,show field 2 w = tup table from hA 2,hl _ _ (hIn r)]
    have hIndex' : index r w = unary (if value.length < 1 then 0 else 1) := by
      change select (selfDelim (unary (current r w).length)) = _
      rw [hNow]
      have hi : selfDelim (unary value.length) = input (![value.length] : Fin 1 → ℕ) := by simp [input,tup]
      rw [hi]
      exact hs ![value.length]
    change lookup (tup [index r w,tup [atRole r (field 1 w),current r w]]) = _
    rw [hIndex',hOld,hNow,List.getElem?_eq_getElem (hIn r)]
    change lookup (tup [unary (if value.length < 1 then 0 else 1),tup [initial r,value]]) =
      if value.isEmpty then initial r else value
    cases value with
    | nil =>
      exact hl [initial r,[]] 0 (by simp)
    | cons b tail =>
      have hLen : ¬ (b :: tail).length < 1 := by simp
      rw [if_neg hLen,hl _ _ (by simp)]
      rfl
  change tup ((List.ofFn read).map fun f => f w) = _
  simp only [List.map_ofFn,Function.comp_def,hAt]

/-- A rejected transition has no updated state. On acceptance, every
packet in the proposed patch is written at its actual physical address. -/
theorem nativePadStoreCommit_polytime (roles : ℕ) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (indices : Fin roles → ℕ) (patch : Option (Fin roles → Str)) (table : List Str),
      (∀ r, indices r < table.length) →
      f (tup [tup (List.ofFn fun r => unary (indices r)),encOpt (patch.map (tup ∘ List.ofFn)),tup table]) =
        encOpt (patch.map fun keys => tup (nativePadStoreWrite indices keys table)) := by
  obtain ⟨write,hWrite,hw⟩ := nativePadStoreWrite_polytime roles
  obtain ⟨slice,hSlice,hs⟩ := Distillation.rawBitSlice_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨subtract,hSubtract,hd⟩ := sub (argument (0 : Fin 1)) (constant 1)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let one := StringTransducers.rewriteBits (unary 1) [] (fun _ => [])
  have hOne : PolyTimeComputable one := StringTransducers.rewriteBits_polytime ..
  let width (w : Str) := subtract (selfDelim (unary (field 1 w).length))
  have hWidth : PolyTimeComputable width := hSubtract.comp
    (StringTransducers.selfDelim_polytime.comp (unaryLength_polytime.comp (hField 1)))
  let payload (w : Str) := slice (tup [field 1 w,one w,width w])
  have hPayload : PolyTimeComputable payload := by
    apply hSlice.comp
    apply tuple_polytime [field 1,one,width]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 1
    · exact hOne
    · exact hWidth
  let args (w : Str) := tup [field 0 w,payload w,field 2 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 0,payload,field 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 0
    · exact hPayload
    · exact hField 2
  let keep (s : Option Bool) (b : Bool) := s.or (some b)
  let first (w : Str) := unary ((w.foldl keep none).getD false).toNat
  have hFirst : PolyTimeComputable first := FiniteStateReadout.polytime keep (fun s => unary (s.getD false).toNat) none
  have hFirstAt (w : Str) (s : Option Bool) : w.foldl keep s = s.or w.head? := by
    induction w generalizing s with
    | nil => cases s <;> rfl
    | cons b w ih => rw [List.foldl_cons,ih]; cases s <;> rfl
  let reject := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hReject : PolyTimeComputable reject := StringTransducers.rewriteBits_polytime ..
  let accept := (fun w : Str => true :: w) ∘ write ∘ args
  have hAccept : PolyTimeComputable accept := (StringTransducers.prepend_polytime [true]).comp (hWrite.comp hArgs)
  refine ⟨fun w => lookup (tup [first (field 1 w),tup [reject w,accept w]]),
    hLookup.comp ((hFirst.comp (hField 1)).tup2 (hReject.tup2 hAccept)),?_⟩
  intro indices patch table hi
  let addresses := tup (List.ofFn fun r => unary (indices r))
  let code := encOpt (patch.map (tup ∘ List.ofFn))
  let a : Fin 3 → Str := ![addresses,code,tup table]
  let w := tup (List.ofFn a)
  have hA (j : Fin 3) : field j w = a j := hF j a
  have hCode : field 1 w = code := hA 1
  have hReject' : reject w = [false] := by simp [reject,StringTransducers.rewriteBits]
  have hFlag : first code = unary patch.isSome.toNat := by
    change unary ((code.foldl keep none).getD false).toNat = _
    rw [hFirstAt]
    cases patch <;> rfl
  change lookup (tup [first (field 1 w),tup [reject w,accept w]]) = _
  rw [hCode,hFlag,hReject']
  cases patch with
  | none =>
    change lookup (tup [unary 0,tup [[false],accept w]]) = _
    rw [hl _ _ (by simp)]
    rfl
  | some keys =>
    change lookup (tup [unary 1,tup [[false],accept w]]) = _
    rw [hl _ _ (by simp)]
    let new := tup (List.ofFn keys)
    have hLen : code.length = new.length+1 := rfl
    have hWidth' : width w = unary new.length := by
      change subtract (selfDelim (unary (field 1 w).length)) = _
      rw [hCode,hLen]
      have hInput : selfDelim (unary (new.length+1)) = input (![new.length+1] : Fin 1 → ℕ) := by
        simp [input,tup]
      rw [hInput,hd]
      rfl
    have hOne' : one w = unary 1 := by simp [one,StringTransducers.rewriteBits]
    have hPayload' : payload w = new := by
      change slice (tup [field 1 w,one w,width w]) = _
      rw [hCode,hOne',hWidth',hs _ _ _ (by omega)]
      change new.take new.length = new
      exact List.take_length
    have hArgs' : args w = tup [addresses,new,tup table] := by
      change tup [field 0 w,payload w,field 2 w] = _
      rw [hA,hPayload',hA]
      rfl
    change true :: write (args w) = _
    rw [hArgs',hw _ _ _ hi]
    rfl

end QSampVerif
