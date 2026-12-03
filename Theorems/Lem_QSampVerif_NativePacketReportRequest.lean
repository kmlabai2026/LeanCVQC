import Theorems.Lem_QSampVerif_TriorthogonalNativePadBank
import Theorems.Lem_QSampVerif_NativeDistillationPhysicalReport

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary HonestSourceEval UnaryTupleArithmetic Distillation

/-- Decode the original raw bits of one packet at its transcript offset.
No private permutation or pad has yet been applied. -/
def nativeRawPacket {reports v : ℕ} (raw : Qubits (reports*(3*7^v))) (i : Fin reports) : Report v :=
  fun pos => (raw (finProdFinEquiv (i,finProdFinEquiv pos))).toNat

private theorem nativeRawPacket_window {reports v : ℕ} (raw : Qubits (reports*(3*7^v))) (i : Fin reports) (padding : Str) :
    (((List.ofFn raw ++ padding).drop (i.val*(3*7^v))).take (3*7^v)) =
      wordStr (flatTrapReport (nativeRawPacket raw i)) := by
  let n := 3*7^v
  have hi : i.val*n+n ≤ reports*n := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right n i.isLt
  have hFirst : i.val*n ≤ (List.ofFn raw).length := by simpa only [List.length_ofFn] using
    (Nat.le_trans (Nat.le_add_right (i.val*n) n) hi)
  have hWidth : n ≤ ((List.ofFn raw).drop (i.val*n)).length := by
    simp only [List.length_drop,List.length_ofFn]
    change n ≤ reports*n-i.val*n
    omega
  rw [List.drop_append_of_le_length hFirst,List.take_append_of_le_length hWidth,list_ofFn_window _ _ hi]
  apply congrArg List.ofFn
  funext j
  have hAddr : (⟨i.val*n+j.val,(Nat.add_lt_add_left j.isLt _).trans_le hi⟩ : Fin (reports*n)) =
      finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val*n+j.val = j.val+n*i.val
    ac_rfl
  change raw ⟨i.val*n+j.val,_⟩ = decide (((raw (finProdFinEquiv
    (i,finProdFinEquiv ((finProdFinEquiv : Positions v ≃ Fin n).symm j)))).toNat : ZMod 2) = 1)
  rw [hAddr,Equiv.apply_symm_apply]
  exact (by decide : ∀ b : Bool, b = decide ((b.toNat : ZMod 2) = 1)) _

theorem nativePacketReportRequest_polytime {reports roles : ℕ} (i : Fin reports)
    (role : Fin roles) (B : MeasurementBasis) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v roles)
      (raw : Qubits (reports*(3*7^v))) (padding : Str),
      f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys keys,List.ofFn raw ++ padding]) =
        nativeTrapReadoutRequest v B π (keys role) (nativeRawPacket raw i) := by
  obtain ⟨slice,hSlice,hs⟩ := rawBitSlice_polytime
  obtain ⟨width,hWidth,hw⟩ := mul (constant 3) (argument (0 : Fin 1))
  obtain ⟨start,hStart,ht⟩ := mul (constant (3*i.val)) (argument (0 : Fin 1))
  obtain ⟨key,hKey,hk⟩ := tupField_polytime role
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
  let flag := unary (match B with | .x => 1 | .z => 0)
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
  have hCut' : cut w = wordStr (flatTrapReport (nativeRawPacket raw i)) := by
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
    exact nativeRawPacket_window raw i padding
  have hKey' : key (field 2 w) = nativePacketKey (keys role) :=
    (congrArg key (hA 2)).trans (hk (fun r => nativePacketKey (keys r)))
  have hBasis' : basis w = flag := by simp [basis,StringTransducers.rewriteBits]
  change tup [field 0 w,basis w,field 1 w,cut w,key (field 2 w)] = _
  rw [hA,hBasis',hA,hCut',hKey']
  cases B <;> rfl

end QSampVerif.TriorthogonalCCZ
