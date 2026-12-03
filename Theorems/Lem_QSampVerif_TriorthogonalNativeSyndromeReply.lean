import Theorems.Lem_QSampVerif_TriorthogonalNativePadBank
import Theorems.Lem_QSampVerif_TriorthogonalNativeSyndromeCheck
import Theorems.Lem_QSampVerif_TriorthogonalHonestSyndromeRead
import Theorems.Lem_QSampVerif_NativeDistillationPhysicalReport
import Theorems.Lem_QSampVerif_UnaryTupleLookup
import Theorems.Lem_QSampVerif_HonestSourceEvalBounds

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary HonestSourceEval UnaryTupleArithmetic Distillation

def syndromeReadSite (i : Fin 36) : Fin 78 :=
  match syndromeReadIndex.symm i with
  | .inl (r,c) => syndromeXSite r c
  | .inr (r,c) => syndromeZSite r c

def syndromeReadBasis (i : Fin 36) : MeasurementBasis :=
  match syndromeReadIndex.symm i with
  | .inl _ => .x
  | .inr _ => .z

theorem syndromeNativeReadSites_eq : syndromeXReadSites ++ syndromeZReadSites = List.ofFn syndromeReadSite := by
  decide

/-- The measured wires follow the exact packet-and-coordinate chart used
to decode the verifier's original reply. -/
theorem nativeSyndromeEval_readout {n ambient : ℕ} (place : Fin 78 × Fin n ↪ Fin ambient) :
    (nativeSyndromeEval place).outW = List.ofFn fun j : Fin (36*n) =>
      let p := (finProdFinEquiv : Fin 36 × Fin n ≃ Fin (36*n)).symm j
      place (syndromeReadSite p.1,p.2) := by
  change (syndromeXReadSites ++ syndromeZReadSites).flatMap
    (fun r => List.ofFn fun j : Fin n => place (r,j)) = _
  rw [syndromeNativeReadSites_eq,List.ofFn_mul,List.flatMap_def,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  let e : Fin 36 × Fin n ≃ Fin (36*n) := finProdFinEquiv
  have hBound : i.val*n+j.val < 36*n := by
    have h := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at h
    omega
  have h : (⟨i.val*n+j.val,hBound⟩ : Fin (36*n)) = e (i,j) := by
    apply Fin.ext
    change i.val*n+j.val = j.val+n*i.val
    ac_rfl
  change place (syndromeReadSite i,j) = place (syndromeReadSite (e.symm ⟨i.val*n+j.val,hBound⟩).1,
    (e.symm ⟨i.val*n+j.val,hBound⟩).2)
  rw [h,Equiv.symm_apply_apply]

/-- Decode the original raw bits of one packet at its transcript offset.
No private permutation or pad has yet been applied. -/
def syndromeRawBlock {v : ℕ} (raw : Qubits (36*(3*7^v))) (i : Fin 36) : Report v :=
  fun pos => (raw (finProdFinEquiv (i,finProdFinEquiv pos))).toNat

def syndromeRawPackets {v : ℕ} (raw : Qubits (36*(3*7^v))) : SyndromeRegisters (Report v) :=
  (fun r c => syndromeRawBlock raw (syndromeReadIndex (.inr (r,c))),
    fun r c => syndromeRawBlock raw (syndromeReadIndex (.inl (r,c))))

private theorem syndromeRawBlock_window {v : ℕ} (raw : Qubits (36*(3*7^v))) (i : Fin 36) (padding : Str) :
    (((List.ofFn raw ++ padding).drop (i.val*(3*7^v))).take (3*7^v)) =
      wordStr (flatTrapReport (syndromeRawBlock raw i)) := by
  let n := 3*7^v
  have hi : i.val*n+n ≤ 36*n := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right n i.isLt
  have hFirst : i.val*n ≤ (List.ofFn raw).length := by simpa only [List.length_ofFn] using
    (Nat.le_trans (Nat.le_add_right (i.val*n) n) hi)
  have hWidth : n ≤ ((List.ofFn raw).drop (i.val*n)).length := by
    simp only [List.length_drop,List.length_ofFn]
    omega
  rw [List.drop_append_of_le_length hFirst,List.take_append_of_le_length hWidth,list_ofFn_window _ _ hi]
  apply congrArg List.ofFn
  funext j
  have hAddr : (⟨i.val*n+j.val,(Nat.add_lt_add_left j.isLt _).trans_le hi⟩ : Fin (36*n)) =
      finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val*n+j.val = j.val+n*i.val
    ac_rfl
  change raw ⟨i.val*n+j.val,_⟩ = decide (((raw (finProdFinEquiv
    (i,finProdFinEquiv ((finProdFinEquiv : Positions v ≃ Fin n).symm j)))).toNat : ZMod 2) = 1)
  rw [hAddr,Equiv.apply_symm_apply]
  exact (by decide : ∀ b : Bool, b = decide ((b.toNat : ZMod 2) = 1)) _

private theorem syndromeReplyRecord_polytime (i : Fin 36) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 78)
      (raw : Qubits (36*(3*7^v))) (padding : Str),
      f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys keys,List.ofFn raw ++ padding]) =
        nativeTrapReadoutRequest v (syndromeReadBasis i) π (keys (syndromeReadSite i)) (syndromeRawBlock raw i) := by
  obtain ⟨slice,hSlice,hs⟩ := rawBitSlice_polytime
  obtain ⟨width,hWidth,hw⟩ := mul (constant 3) (argument (0 : Fin 1))
  obtain ⟨start,hStart,ht⟩ := mul (constant (3*i.val)) (argument (0 : Fin 1))
  obtain ⟨key,hKey,hk⟩ := tupField_polytime (syndromeReadSite i)
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let put := selfDelim ∘ field 0
  have hPut : PolyTimeComputable put := StringTransducers.selfDelim_polytime.comp (hField 0)
  let cut (w : Str) := slice (tup [field 3 w,start (put w),width (put w)])
  have hCut : PolyTimeComputable cut := by
    apply hSlice.comp
    apply tuple_polytime [field 3,start ∘ put,width ∘ put]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 3
    · exact hStart.comp hPut
    · exact hWidth.comp hPut
  let flag := unary (match syndromeReadBasis i with | .x => 1 | .z => 0)
  let basis := StringTransducers.rewriteBits flag [] (fun _ => [])
  have hBasis : PolyTimeComputable basis := StringTransducers.rewriteBits_polytime ..
  let fs := [field 0,basis,field 1,cut,key ∘ field 2]
  refine ⟨fun w => tup (fs.map fun f => f w),tuple_polytime fs ?_,?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hBasis
    · exact hField 1
    · exact hCut
    · exact hKey.comp (hField 2)
  intro v π keys raw padding
  let a : Fin 4 → Str := ![unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys keys,List.ofFn raw ++ padding]
  let w := tup (List.ofFn a)
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hPut' : put w = input (![7^v] : Fin 1 → ℕ) := by
    change selfDelim (field 0 w) = _
    rw [hA]
    simp [input,tup,a]
  have hCut' : cut w = wordStr (flatTrapReport (syndromeRawBlock raw i)) := by
    change slice (tup [field 3 w,start (put w),width (put w)]) = _
    have hStart' : start (put w) = unary (i.val*(3*7^v)) := by
      rw [hPut',ht]
      change unary (3*i.val*7^v) = unary (i.val*(3*7^v))
      congr 1
      ac_rfl
    have hFit : i.val*(3*7^v)+3*7^v ≤ (List.ofFn raw ++ padding).length := by
      rw [← Nat.succ_mul,List.length_append,List.length_ofFn]
      exact (Nat.mul_le_mul_right _ i.isLt).trans (Nat.le_add_right ..)
    have hWidth' : width (put w) = unary (3*7^v) := hPut' ▸ hw ![7^v]
    rw [show field 3 w = List.ofFn raw ++ padding from hA 3,hStart',hWidth',hs _ _ _ hFit]
    exact syndromeRawBlock_window raw i padding
  have hKey' : key (field 2 w) = nativePacketKey (keys (syndromeReadSite i)) :=
    (congrArg key (hA 2)).trans (hk (fun r => nativePacketKey (keys r)))
  have hBasis' : basis w = flag := by simp [basis,StringTransducers.rewriteBits]
  change tup [field 0 w,basis w,field 1 w,cut w,key (field 2 w)] = _
  rw [hA,hBasis',hA,hCut',hKey']
  cases h : syndromeReadBasis i <;> simp only [flag,h] <;> rfl

open Classical in
/-- The clipped reply is fed to the strict checks using the exact key table
after the public syndrome CNOTs. Padding beyond the 36 packets is ignored. -/
theorem nativeSyndromeReply_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 78)
      (raw : Qubits (36*(3*7^v))) (padding : Str),
      f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys keys,List.ofFn raw ++ padding]) =
        [decide (zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys keys)) (syndromeRawPackets raw))] := by
  choose record hRecord hR using syndromeReplyRecord_polytime
  obtain ⟨check,hCheck,hc⟩ := nativeSyndromeCheck_polytime
  obtain ⟨update,hUpdate,hu⟩ := nativeSyndromeKeys_polytime
  obtain ⟨width,hWidth,hw⟩ := mul (constant 3) (argument (0 : Fin 1))
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let put := selfDelim ∘ field 0
  let keyBank (w : Str) := update (tup [width (put w),field 2 w])
  have hKeyBank : PolyTimeComputable keyBank := hUpdate.comp
    ((hWidth.comp (StringTransducers.selfDelim_polytime.comp (hField 0))).tup2 (hField 2))
  let fs := [field 0,field 1,keyBank,field 3]
  let args (w : Str) := tup (fs.map fun f => f w)
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime fs
    intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hKeyBank
    · exact hField 3
  let rows (w : Str) := tup ((List.ofFn record).map fun f => f w)
  have hRows : PolyTimeComputable rows := by
    apply tuple_polytime
    intro f hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
    exact hRecord i
  refine ⟨check ∘ rows ∘ args,hCheck.comp (hRows.comp hArgs),?_⟩
  intro v π keys raw padding
  let table := wireList (List.ofFn (flatTrapPermutation π))
  let bits := List.ofFn raw ++ padding
  let a : Fin 4 → Str := ![unary (7^v),table,nativePacketKeys keys,bits]
  let w := tup (List.ofFn a)
  let finalKeys := runSyndromeKeys keys
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hPut' : put w = input (![7^v] : Fin 1 → ℕ) := by
    change selfDelim (field 0 w) = _
    rw [hA]
    simp [input,tup,a]
  have hK : keyBank w = nativePacketKeys finalKeys := by
    change update (tup [width (put w),field 2 w]) = _
    rw [hPut',hw,hA]
    exact hu keys
  have hArgs' : args w = tup [unary (7^v),table,nativePacketKeys finalKeys,bits] := by
    change tup [field 0 w,field 1 w,keyBank w,field 3 w] = _
    rw [hA,hA,hA,hK]
    rfl
  let req := syndromeCheckRequest π (syndromeReportKeys finalKeys) (syndromeRawPackets raw)
  have hReq : tup ((List.ofFn record).map fun f => f (args w)) = req := by
    rw [List.map_ofFn]
    apply congrArg tup
    apply congrArg List.ofFn
    funext i
    change record i (args w) = _
    rw [hArgs',hR]
    have he : syndromeReadIndex (syndromeReadIndex.symm i) = i := Equiv.apply_symm_apply _ _
    cases e : syndromeReadIndex.symm i with
    | inl a =>
      rw [e] at he
      simp only [syndromeRawPackets,syndromeReportKeys,syndromeReadSite,syndromeReadBasis,e,he]
      rfl
    | inr a =>
      rw [e] at he
      simp only [syndromeRawPackets,syndromeReportKeys,syndromeReadSite,syndromeReadBasis,e,he]
      rfl
  change check (tup ((List.ofFn record).map fun f => f (args w))) = _
  rw [hReq]
  exact hc π (syndromeReportKeys finalKeys) (syndromeRawPackets raw)

open Classical in
/-- A short prover reply always rejects. Any longer reply checks exactly
the physical syndrome report prefix, with the actual pre-syndrome keys. -/
theorem nativeSyndromeClippedReply_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 78) (raw : Str),
      f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys keys,raw]) =
        if 36*(3*7^v) ≤ raw.length then
          [decide (zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys keys))
            (syndromeRawPackets (fun i => raw.getD i.val false)))]
        else [false] := by
  obtain ⟨check,hCheck,hc⟩ := nativeSyndromeReply_polytime
  obtain ⟨pick,hPick,hp⟩ := unaryTupleLookup_polytime
  obtain ⟨size,hSize,hs⟩ := mul (constant (36*3)) (argument (0 : Fin 1))
  obtain ⟨enough,hEnough,he⟩ := ifLt (argument (0 : Fin 2)) (argument 1) (constant 0) (constant 1)
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let count (w : Str) := unary (field 3 w).length
  have hCount : PolyTimeComputable count := unaryLength_polytime.comp (hField 3)
  let width := size ∘ selfDelim ∘ field 0
  have hWidth : PolyTimeComputable width := hSize.comp (StringTransducers.selfDelim_polytime.comp (hField 0))
  let select (w : Str) := enough (tup [count w,width w])
  have hSelect : PolyTimeComputable select := hEnough.comp (hCount.tup2 hWidth)
  let reject := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hReject : PolyTimeComputable reject := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => pick (tup [select w,tup [reject w,check w]]),hPick.comp (hSelect.tup2 (hReject.tup2 hCheck)),?_⟩
  intro v π keys raw
  let table := wireList (List.ofFn (flatTrapPermutation π))
  let a : Fin 4 → Str := ![unary (7^v),table,nativePacketKeys keys,raw]
  let w := tup (List.ofFn a)
  let n := 36*(3*7^v)
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hCount' : count w = unary raw.length := by
    change unary (field 3 w).length = _
    rw [hA]
    rfl
  have hWidth' : width w = unary n := by
    change size (selfDelim (field 0 w)) = _
    rw [hA]
    have hInput : selfDelim (unary (7^v)) = input (![7^v] : Fin 1 → ℕ) := by simp [input,tup]
    change size (selfDelim (unary (7^v))) = _
    rw [hInput,hs]
    change unary (36*3*7^v) = unary (36*(3*7^v))
    rw [Nat.mul_assoc]
  have hSelect' : select w = unary (if raw.length < n then 0 else 1) := by
    change enough (tup [count w,width w]) = _
    rw [hCount',hWidth']
    exact he ![raw.length,n]
  have hReject' : reject w = [false] := by simp [reject,StringTransducers.rewriteBits]
  change pick (tup [select w,tup [reject w,check w]]) = _
  rw [hSelect',hReject']
  by_cases hFit : n ≤ raw.length
  · let report (i : Fin n) := raw.getD i.val false
    have hReport : List.ofFn report = raw.take n := by
      apply List.ext_getElem
      · simp only [List.length_ofFn,List.length_take,Nat.min_eq_left hFit]
      · intro i hi hj
        rw [List.getElem_ofFn,List.getElem_take]
        exact List.getD_eq_getElem _ _ _
    have hRaw : List.ofFn report ++ raw.drop n = raw := hReport ▸ List.take_append_drop n raw
    have hAt : check w = [decide (zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys keys))
        (syndromeRawPackets report))] := by
      have hz := hc π keys report (raw.drop n)
      rw [hRaw] at hz
      exact hz
    rw [if_neg (Nat.not_lt_of_ge hFit),if_pos hFit,hp _ _ (by simp)]
    exact hAt
  · rw [if_pos (Nat.lt_of_not_ge hFit),if_neg hFit,hp _ _ (by simp)]
    rfl

end QSampVerif.TriorthogonalCCZ
