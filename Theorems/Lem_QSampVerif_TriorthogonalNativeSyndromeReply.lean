import Theorems.Lem_QSampVerif_NativePacketReportRequest
import Theorems.Lem_QSampVerif_TriorthogonalNativeSyndromeCheck
import Theorems.Lem_QSampVerif_TriorthogonalHonestSyndromeRead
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

abbrev syndromeRawBlock {v : ℕ} (raw : Qubits (36*(3*7^v))) (i : Fin 36) : Report v :=
  nativeRawPacket raw i

def syndromeRawPackets {v : ℕ} (raw : Qubits (36*(3*7^v))) : SyndromeRegisters (Report v) :=
  (fun r c => syndromeRawBlock raw (syndromeReadIndex (.inr (r,c))),
    fun r c => syndromeRawBlock raw (syndromeReadIndex (.inl (r,c))))

open Classical in
/-- The clipped reply is fed to the strict checks using the exact key table
after the public syndrome CNOTs. Padding beyond the 36 packets is ignored. -/
theorem nativeSyndromeReply_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 78)
      (raw : Qubits (36*(3*7^v))) (padding : Str),
      f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys keys,List.ofFn raw ++ padding]) =
        [decide (zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys keys)) (syndromeRawPackets raw))] := by
  choose record hRecord hR using (fun i : Fin 36 =>
    nativePacketReportRequest_polytime i (syndromeReadSite i) (syndromeReadBasis i))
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
