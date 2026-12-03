import Theorems.Lem_QSampVerif_NativePacketReportRequest
import Theorems.Lem_QSampVerif_UnaryTupleLookup
import Theorems.Lem_QSampVerif_HonestSourceEvalBounds

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary TriorthogonalCCZ
  HonestSourceEval UnaryTupleArithmetic

theorem nativeReply_take_ofFn (raw : Str) (n : ℕ) (hn : n ≤ raw.length) :
    List.ofFn (fun i : Fin n => raw.getD i.val false) ++ raw.drop n = raw := by
  have hPrefix : List.ofFn (fun i : Fin n => raw.getD i.val false) = raw.take n := by
    apply List.ext_getElem
    · simp only [List.length_ofFn,List.length_take,Nat.min_eq_left hn]
    · intro i hi hj
      rw [List.getElem_ofFn,List.getElem_take]
      exact List.getD_eq_getElem _ _ _
  rw [hPrefix,List.take_append_drop]

/-- An authenticated reply must contain every original physical bit
before its decoded result may change the verifier's live state. -/
theorem nativeAuthenticatedReplyGuard_polytime (packets : ℕ) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ width (raw answer : Str),
      f (tup [unary width,raw,answer]) = if packets*(3*width) ≤ raw.length then answer else [false] := by
  obtain ⟨pick,hPick,hp⟩ := unaryTupleLookup_polytime
  obtain ⟨size,hSize,hs⟩ := mul (constant (packets*3)) (argument (0 : Fin 1))
  obtain ⟨enough,hEnough,he⟩ := ifLt (argument (0 : Fin 2)) (argument 1) (constant 0) (constant 1)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let count (w : Str) := unary (field 1 w).length
  have hCount : PolyTimeComputable count := unaryLength_polytime.comp (hField 1)
  let expected := size ∘ selfDelim ∘ field 0
  have hExpected : PolyTimeComputable expected := hSize.comp (StringTransducers.selfDelim_polytime.comp (hField 0))
  let select (w : Str) := enough (tup [count w,expected w])
  have hSelect : PolyTimeComputable select := hEnough.comp (hCount.tup2 hExpected)
  let reject := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hReject : PolyTimeComputable reject := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => pick (tup [select w,tup [reject w,field 2 w]]),hPick.comp (hSelect.tup2 (hReject.tup2 (hField 2))),?_⟩
  intro width raw answer
  let a : Fin 3 → Str := ![unary width,raw,answer]
  let w := tup (List.ofFn a)
  let n := packets*(3*width)
  have hA (j : Fin 3) : field j w = a j := hF j a
  have hCount' : count w = unary raw.length := congrArg (fun bits : Str => unary bits.length) (hA 1)
  have hExpected' : expected w = unary n := by
    change size (selfDelim (field 0 w)) = _
    rw [hA]
    change size (selfDelim (unary width)) = _
    have hi : selfDelim (unary width) = input (![width] : Fin 1 → ℕ) := by simp [input,tup]
    rw [hi,hs]
    change unary (packets*3*width) = unary (packets*(3*width))
    rw [Nat.mul_assoc]
  have hSelect' : select w = unary (if raw.length < n then 0 else 1) := by
    change enough (tup [count w,expected w]) = _
    rw [hCount',hExpected']
    exact he ![raw.length,n]
  have hReject' : reject w = [false] := by simp [reject,StringTransducers.rewriteBits]
  change pick (tup [select w,tup [reject w,field 2 w]]) = _
  rw [hSelect',hReject',show field 2 w = answer from hA 2]
  by_cases h : n ≤ raw.length
  · rw [if_neg (Nat.not_lt_of_ge h),if_pos h,hp _ _ (by simp)]
    rfl
  · rw [if_pos (Nat.lt_of_not_ge h),if_neg h,hp _ _ (by simp)]
    rfl

/-- An authenticated direct report uses the original clipped physical
packet under its actual live key and chosen X or Z basis. -/
theorem nativeDirectPacketReply_polytime (B : MeasurementBasis) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (key : Pad (Positions v)) (raw : Str),
      f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKey key,raw]) =
        if 3*7^v ≤ raw.length then
          encOptBool (B.decode v π key (nativeRawPacket (reports := 1) (fun i => raw.getD i.val false) 0))
        else [false] := by
  obtain ⟨request,hRequest,hr⟩ := nativePacketReportRequest_polytime (0 : Fin 1) (0 : Fin 1) B
  obtain ⟨decode,hDecode,hd⟩ := nativeTrapReportFromPermutation_polytime
  obtain ⟨guard,hGuard,hg⟩ := nativeAuthenticatedReplyGuard_polytime 1
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let args (w : Str) := tup [field 0 w,field 1 w,tup [field 2 w],field 3 w]
  have hKey : PolyTimeComputable (fun w => tup [field 2 w]) := by
    simpa only [Function.comp_def,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      StringTransducers.selfDelim_polytime.comp (hField 2)
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 0,field 1,(fun w => tup [field 2 w]),field 3]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hKey
    · exact hField 3
  let answer := decode ∘ request ∘ args
  have hAnswer : PolyTimeComputable answer := hDecode.comp (hRequest.comp hArgs)
  refine ⟨fun w => guard (tup [field 0 w,field 3 w,answer w]),hGuard.comp (tuple_polytime [field 0,field 3,answer] ?_),?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 0
    · exact hField 3
    · exact hAnswer
  intro v π key raw
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let a : Fin 4 → Str := ![unary (7^v),perm,nativePacketKey key,raw]
  let w := tup (List.ofFn a)
  have hA (j : Fin 4) : field j w = a j := hF j a
  change guard (tup [field 0 w,field 3 w,answer w]) = _
  rw [show field 0 w = unary (7^v) from hA 0,show field 3 w = raw from hA 3,hg]
  simp only [Nat.one_mul]
  by_cases h : 3*7^v ≤ raw.length
  · rw [if_pos h,if_pos h]
    let report (i : Fin (1*(3*7^v))) := raw.getD i.val false
    have hRaw : List.ofFn report ++ raw.drop (1*(3*7^v)) = raw := nativeReply_take_ofFn _ _ (by simpa)
    have hArgs' : args w = tup [unary (7^v),perm,nativePacketKeys (fun _ : Fin 1 => key),raw] := by
      change tup [field 0 w,field 1 w,tup [field 2 w],field 3 w] = _
      rw [hA,hA,hA,hA,nativePacketKeys,List.ofFn_succ,List.ofFn_zero]
      rfl
    change decode (request (args w)) = _
    rw [hArgs']
    have hReq := hr π (fun _ => key) report (raw.drop (1*(3*7^v)))
    rw [hRaw] at hReq
    exact (congrArg decode hReq).trans (hd v B π key (nativeRawPacket report 0))
  · rw [if_neg h,if_neg h]

end QSampVerif
