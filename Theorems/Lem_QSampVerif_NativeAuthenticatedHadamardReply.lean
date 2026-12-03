import Theorems.Lem_QSampVerif_NativeAuthenticatedBellReply
import Theorems.Lem_QSampVerif_NativeLogicalFrame
import Theorems.Lem_QSampVerif_UnaryTupleLookup

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary TriorthogonalCCZ
  HonestSourceEval UnaryTupleArithmetic

/-- A successful Hadamard Bell report updates the key of the second
resource packet in place. A rejected report has no live output key. -/
theorem nativeHadamardBellFrame_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (key : Pad (Positions v)) (label : Option BellLabel),
      f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKey key,nativeBellLabelCode label]) =
        encOpt (label.map fun b => nativePacketKey (absorbLogicalFrame π key b.1 b.2)) := by
  obtain ⟨applyFrame,hFrame,hf⟩ := nativeAbsorbLogicalFrame_polytime
  obtain ⟨pick,hPick,hp⟩ := unaryTupleLookup_polytime
  obtain ⟨present,hPresent,hpr⟩ := FiniteStateReadout.bounded_polytime 3
    (fun w : Str => unary (w.getD 0 false).toNat)
  choose bit hBit hB using (fun j : Fin 2 => FiniteStateReadout.bounded_polytime 3
    (fun w : Str => [w.getD (1+j.val) false]))
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let bitX := bit 0 ∘ field 3
  let bitZ := bit 1 ∘ field 3
  let fs := [field 0,field 1,field 2,bitX,bitZ]
  let args (w : Str) := tup (fs.map fun f => f w)
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime fs
    intro f hf'
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf'
    rcases hf' with rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hField 2
    · exact (hBit 0).comp (hField 3)
    · exact (hBit 1).comp (hField 3)
  let reject := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hReject : PolyTimeComputable reject := StringTransducers.rewriteBits_polytime ..
  let accept := (fun w : Str => true :: w) ∘ applyFrame ∘ args
  have hAccept : PolyTimeComputable accept := (StringTransducers.prepend_polytime [true]).comp (hFrame.comp hArgs)
  refine ⟨fun w => pick (tup [present (field 3 w),tup [reject w,accept w]]),
    hPick.comp ((hPresent.comp (hField 3)).tup2 (hReject.tup2 hAccept)),?_⟩
  intro v π key label
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let a : Fin 4 → Str := ![unary (7^v),perm,nativePacketKey key,nativeBellLabelCode label]
  let w := tup (List.ofFn a)
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hCode : field 3 w = nativeBellLabelCode label := hA 3
  have hReject' : reject w = [false] := by simp [reject,StringTransducers.rewriteBits]
  change pick (tup [present (field 3 w),tup [reject w,accept w]]) = _
  rw [hCode,hReject']
  cases label with
  | none =>
    rw [hpr _ (by decide)]
    change pick (tup [unary 0,tup [[false],accept w]]) = _
    rw [hp _ _ (by simp)]
    rfl
  | some b =>
    have hBitX : bitX w = [b.1] := by
      change bit 0 (field 3 w) = _
      rw [hCode,hB _ _ (by simp [nativeBellLabelCode])]
      rfl
    have hBitZ : bitZ w = [b.2] := by
      change bit 1 (field 3 w) = _
      rw [hCode,hB _ _ (by simp [nativeBellLabelCode])]
      rfl
    have hArgs' : args w = tup [unary (7^v),perm,nativePacketKey key,[b.1],[b.2]] := by
      change tup [field 0 w,field 1 w,field 2 w,bitX w,bitZ w] = _
      rw [hA,hA,hA,hBitX,hBitZ]
      rfl
    rw [hpr _ (by simp [nativeBellLabelCode])]
    change pick (tup [unary 1,tup [[false],accept w]]) = _
    rw [hp _ _ (by simp)]
    change true :: applyFrame (args w) = _
    rw [hArgs',hf]
    rfl

/-- The actual Hadamard consumption reads the original data and first
resource packet. The second resource's physical wire is the live output. -/
theorem nativeHadamardReadReply_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (input first second : Pad (Positions v))
      (raw : Qubits (2*(3*7^v))) (padding : Str),
      f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys ![input,first],
        nativePacketKey second,List.ofFn raw ++ padding]) =
        encOpt ((decodeBell v π input first (nativeBellRawPair (pairs := 1) raw 0)).map
          fun b => nativePacketKey (absorbLogicalFrame π second b.1 b.2)) := by
  obtain ⟨bell,hBell,hb⟩ := nativeBellReadReply_polytime 1
  obtain ⟨frame,hFrame,hf⟩ := nativeHadamardBellFrame_polytime
  obtain ⟨label,hLabel,hl⟩ := tupField_polytime (0 : Fin 1)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let bellArgs (w : Str) := tup [field 0 w,field 1 w,field 2 w,field 4 w]
  have hBellArgs : PolyTimeComputable bellArgs := by
    apply tuple_polytime [field 0,field 1,field 2,field 4]
    intro f hf'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf'
    rcases hf' with rfl | rfl | rfl | rfl <;> exact hField _
  let outcome := label ∘ bell ∘ bellArgs
  let frameArgs (w : Str) := tup [field 0 w,field 1 w,field 3 w,outcome w]
  have hFrameArgs : PolyTimeComputable frameArgs := by
    apply tuple_polytime [field 0,field 1,field 3,outcome]
    intro f hf'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf'
    rcases hf' with rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hField 3
    · exact hLabel.comp (hBell.comp hBellArgs)
  refine ⟨frame ∘ frameArgs,hFrame.comp hFrameArgs,?_⟩
  intro v π input first second raw padding
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let keys : RegisterKeys v 2 := ![input,first]
  let bits := List.ofFn raw ++ padding
  let a : Fin 5 → Str := ![unary (7^v),perm,nativePacketKeys keys,nativePacketKey second,bits]
  let w := tup (List.ofFn a)
  let result := decodeBell v π input first (nativeBellRawPair (pairs := 1) raw 0)
  have hA (j : Fin 5) : field j w = a j := hF j a
  have hArgs : bellArgs w = tup [unary (7^v),perm,nativePacketKeys keys,bits] := by
    change tup [field 0 w,field 1 w,field 2 w,field 4 w] = _
    rw [hA,hA,hA,hA]
    rfl
  have hOut : outcome w = nativeBellLabelCode result := by
    change label (bell (bellArgs w)) = _
    rw [hArgs,show bell (tup [unary (7^v),perm,nativePacketKeys keys,bits]) = _ from hb π keys raw padding,hl]
    rfl
  change frame (tup [field 0 w,field 1 w,field 3 w,outcome w]) = _
  rw [hA,hA,hA,hOut]
  exact hf π second result

end QSampVerif
