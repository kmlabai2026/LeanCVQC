import Theorems.Lem_QSampVerif_NativeAuthenticatedHadamardReply
import Theorems.Lem_QSampVerif_FramedListUpdate
import Theorems.Lem_QSampVerif_NativeDistillationReportAssembly

set_option autoImplicit false
set_option maxHeartbeats 1750000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic
open TrapCode TriorthogonalCCZ CCZInjection Distillation

private theorem constantWord_polytime (word : Str) : PolyTimeComputable (fun _ : Str => word) := by
  have h : StringTransducers.rewriteBits word [] (fun _ => []) = fun _ => word := by
    funext w
    simp [StringTransducers.rewriteBits,List.flatMap_eq_nil_iff]
  rw [← h]
  exact StringTransducers.rewriteBits_polytime ..

/-- A successful read replaces one live record with the surviving packet's
address and its updated private key. Rejection has the canonical encoding. -/
theorem framedPacketUpdate_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (records : List Str) (i : ℕ) (address : Str) (result : Option Str), i < records.length →
      f (tup [tup records,unary i,address,encOpt result]) =
        encOpt (result.map fun key => tup (records.set i (tup [address,key]))) := by
  obtain ⟨replace,hReplace,hr⟩ := framedListSet_polytime
  obtain ⟨slice,hSlice,hs⟩ := rawBitSlice_polytime
  obtain ⟨subOne,hSubOne,hd⟩ := sub (argument (0 : Fin 1)) (constant 1)
  obtain ⟨select,hSelect,hsel⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let step (start : Option Bool) (b : Bool) := start.or (some b)
  let first (w : Str) := unary ((w.foldl step none).getD false).toNat
  have hFirst : PolyTimeComputable first := FiniteStateReadout.polytime step
    (fun s => unary (s.getD false).toNat) none
  have hFold (w : Str) (a : Option Bool) : w.foldl step a = a.or w.head? := by
    induction w generalizing a with
    | nil => cases a <;> rfl
    | cons b bs ih => rw [List.foldl_cons,ih]; cases a <;> rfl
  let flag := first ∘ field 3
  have hFlag : PolyTimeComputable flag := hFirst.comp (hField 3)
  let len := subOne ∘ selfDelim ∘ (fun w : Str => unary w.length) ∘ field 3
  have hLen : PolyTimeComputable len :=
    hSubOne.comp (StringTransducers.selfDelim_polytime.comp (unaryLength_polytime.comp (hField 3)))
  let payload (w : Str) := slice (tup [field 3 w,unary 1,len w])
  have hPayload : PolyTimeComputable payload := by
    apply hSlice.comp
    apply tuple_polytime [field 3,fun _ => unary 1,len]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 3
    · exact constantWord_polytime _
    · exact hLen
  let value (w : Str) := tup [field 2 w,payload w]
  have hValue : PolyTimeComputable value := (hField 2).tup2 hPayload
  let update (w : Str) := true :: replace (tup [field 0 w,field 1 w,value w])
  have hUpdate : PolyTimeComputable update := by
    apply (StringTransducers.prepend_polytime [true]).comp
    apply hReplace.comp
    apply tuple_polytime [field 0,field 1,value]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals first | exact hField _ | exact hValue
  let options (w : Str) := tup [[false],update w]
  have hOptions : PolyTimeComputable options := (constantWord_polytime [false]).tup2 hUpdate
  refine ⟨fun w => select (tup [flag w,options w]),hSelect.comp (hFlag.tup2 hOptions),?_⟩
  intro records i address result hi
  let a : Fin 4 → Str := ![tup records,unary i,address,encOpt result]
  let w := tup (List.ofFn a)
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hFlag' : flag w = unary result.isSome.toNat := by
    change unary (((field 3 w).foldl step none).getD false).toNat = _
    rw [show field 3 w = encOpt result from hA 3,hFold]
    cases result <;> rfl
  change select (tup [flag w,tup [[false],update w]]) = _
  rw [hFlag']
  cases result with
  | none => exact hsel _ 0 (by simp)
  | some key =>
    have hLen' : len w = unary key.length := by
      change subOne (selfDelim (unary (field 3 w).length)) = _
      rw [show field 3 w = true::key from hA 3,List.length_cons]
      have hIn : selfDelim (unary (key.length+1)) = input ![key.length+1] := by simp [input,tup]
      rw [hIn,hd]
      rfl
    have hPayload' : payload w = key := by
      change slice (tup [field 3 w,unary 1,len w]) = _
      rw [show field 3 w = true::key from hA 3,hLen',hs (true::key) 1 key.length (by simp [Nat.add_comm])]
      simp
    have hUpdate' : update w = encOpt (some (tup (records.set i (tup [address,key])))) := by
      change true :: replace (tup [field 0 w,field 1 w,tup [field 2 w,payload w]]) = _
      rw [show field 0 w = tup records from hA 0,show field 1 w = unary i from hA 1,
        show field 2 w = address from hA 2,hPayload',hr _ _ _ hi]
      rfl
    change select (tup [unary 1,tup [[false],update w]]) = _
    rw [hsel _ 1 (by simp),hUpdate']
    rfl

/-- Check the actual padded Hadamard Bell reply and atomically update the
logical wire's active packet with the surviving H endpoint and new pad. -/
theorem targetHadamardAdvance_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (input first second : Pad (Positions v))
      (raw : Qubits (2*(3*7^v))) (padding : Str)
      (records : List Str) (i : ℕ) (address : Str), i < records.length →
      f (tup [tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys ![input,first],
        nativePacketKey second,List.ofFn raw++padding],tup records,unary i,address]) =
        encOpt ((decodeBell v π input first (nativeBellRawPair (pairs := 1) raw 0)).map
          fun b => tup (records.set i (tup [address,nativePacketKey (absorbLogicalFrame π second b.1 b.2)]))) := by
  obtain ⟨reply,hReply,hr⟩ := nativeHadamardReadReply_polytime
  obtain ⟨update,hUpdate,hu⟩ := framedPacketUpdate_polytime
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let args (w : Str) := tup [field 1 w,field 2 w,field 3 w,reply (field 0 w)]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 1,field 2,field 3,reply ∘ field 0]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hReply.comp (hField 0)
  refine ⟨update ∘ args,hUpdate.comp hArgs,?_⟩
  intro v π input first second raw padding records i address hi
  let request := tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys ![input,first],
    nativePacketKey second,List.ofFn raw++padding]
  let a : Fin 4 → Str := ![request,tup records,unary i,address]
  let w := tup (List.ofFn a)
  have hA (j : Fin 4) : field j w = a j := hF j a
  change update (tup [field 1 w,field 2 w,field 3 w,reply (field 0 w)]) = _
  rw [show field 1 w = tup records from hA 1,show field 2 w = unary i from hA 2,
    show field 3 w = address from hA 3,show field 0 w = request from hA 0]
  have hReply' := hr π input first second raw padding
  change reply request = _ at hReply'
  rw [hReply',hu _ _ _ _ hi]
  simp only [Option.map_map,Function.comp_def]

/-- Decode the terminal Z packet from its complete physical prefix. Extra
bits in the interpreter's publicly padded report do not change the result. -/
theorem targetTerminalReadReply_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (pad : Pad (Positions v)) (raw : Report v) (padding : Str),
      f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKey pad,
        wordStr (flatTrapReport raw)++padding]) = encOptBool (MeasurementBasis.z.decode v π pad raw) := by
  obtain ⟨decode,hDecode,hd⟩ := nativeTrapReportFromPermutation_polytime
  obtain ⟨slice,hSlice,hs⟩ := rawBitSlice_polytime
  obtain ⟨width,hWidth,hw⟩ := mul (constant 3) (argument (0 : Fin 1))
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let size := width ∘ selfDelim ∘ field 0
  have hSize : PolyTimeComputable size := hWidth.comp (StringTransducers.selfDelim_polytime.comp (hField 0))
  let data (w : Str) := slice (tup [field 3 w,[],size w])
  have hData : PolyTimeComputable data := by
    apply hSlice.comp
    apply tuple_polytime [field 3,fun _ => [],size]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 3
    · exact constantWord_polytime []
    · exact hSize
  let args (w : Str) := tup [field 0 w,[],field 1 w,data w,field 2 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 0,fun _ => [],field 1,data,field 2]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact constantWord_polytime [] | exact hData
  refine ⟨decode ∘ args,hDecode.comp hArgs,?_⟩
  intro v π pad raw padding
  let rawWord := wordStr (flatTrapReport raw)
  let a : Fin 4 → Str := ![unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKey pad,rawWord++padding]
  let w := tup (List.ofFn a)
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hSize' : size w = unary (3*7^v) := by
    change width (selfDelim (field 0 w)) = _
    rw [show field 0 w = unary (7^v) from hA 0]
    have hIn : selfDelim (unary (7^v)) = input ![7^v] := by simp [input,tup]
    rw [hIn,hw]
    rfl
  have hLen : rawWord.length = 3*7^v := List.length_ofFn
  have hData' : data w = rawWord := by
    change slice (tup [field 3 w,unary 0,size w]) = _
    rw [show field 3 w = rawWord++padding from hA 3,hSize',
      hs (rawWord++padding) 0 (3*7^v) (by simp [hLen]),List.drop_zero,← hLen,List.take_left]
  change decode (tup [field 0 w,[],field 1 w,data w,field 2 w]) = _
  rw [hA 0,hA 1,hA 2,hData']
  exact hd v .z π pad raw

end QSampVerif
