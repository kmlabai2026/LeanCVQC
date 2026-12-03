import Theorems.Lem_QSampVerif_NativeControlledCNOTReply
import Theorems.Lem_QSampVerif_NativeAuthenticatedReplyGuard

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary GardenHose TriorthogonalCCZ
  HonestSourceEval UnaryTupleArithmetic

/-- In the literal CCZ use the first decoded bit controls a Z correction;
the second and third decoded bits each control one X correction. -/
def nativeCCZPauliCorrection (g : Fin 3) (c : Bool) : Bool × Bool :=
  (c && decide (g ≠ 0),c && decide (g = 0))

private theorem appendAcceptedPacketKey_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (keys : Option Str) (key : Str),
      f (tup [encOpt keys,key]) = encOpt (keys.map fun data => data ++ selfDelim key) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let keep (state : Option Bool) (b : Bool) := state.or (some b)
  let index (w : Str) := unary ((w.foldl keep none).getD false).toNat
  have hIndex : PolyTimeComputable index := FiniteStateReadout.polytime keep (fun s => unary (s.getD false).toNat) none
  have hHead (w : Str) (s : Option Bool) : w.foldl keep s = s.or w.head? := by
    induction w generalizing s with
    | nil => cases s <;> rfl
    | cons b w ih => rw [List.foldl_cons,ih]; cases s <;> rfl
  let reject := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hReject : PolyTimeComputable reject := StringTransducers.rewriteBits_polytime ..
  let accept (w : Str) := field 0 w ++ selfDelim (field 1 w)
  have hAccept : PolyTimeComputable accept := (hField 0).append (StringTransducers.selfDelim_polytime.comp (hField 1))
  refine ⟨fun w => lookup (tup [index (field 0 w),tup [reject w,accept w]]),
    hLookup.comp ((hIndex.comp (hField 0)).tup2 (hReject.tup2 hAccept)),?_⟩
  intro keys key
  let w := tup [encOpt keys,key]
  have h0 : field 0 w = encOpt keys := hF 0 ![encOpt keys,key]
  have h1 : field 1 w = key := hF 1 ![encOpt keys,key]
  have hIndex' : index (field 0 w) = unary keys.isSome.toNat := by
    change unary (((field 0 w).foldl keep none).getD false).toNat = _
    rw [h0,hHead]
    cases keys <;> rfl
  have hReject' : reject w = [false] := by simp [reject,StringTransducers.rewriteBits]
  have hAccept' : accept w = encOpt keys ++ selfDelim key := by
    change field 0 w ++ selfDelim (field 1 w) = _
    rw [h0,h1]
  change lookup (tup [index (field 0 w),tup [reject w,accept w]]) = _
  rw [hIndex',hReject',hAccept']
  cases keys with
  | none =>
    change lookup (tup [unary 0,tup [[false],encOpt none ++ selfDelim key]]) = _
    rw [hl _ _ (by simp)]
    rfl
  | some data =>
    change lookup (tup [unary 1,tup [[false],encOpt (some data) ++ selfDelim key]]) = _
    rw [hl _ _ (by simp)]
    rfl

/-- One controlled use returns the four chosen member output keys in
track order followed by the key of the additional Pauli-corrected wire.
The clipped reply must contain all sixteen physical packet reads. -/
theorem nativeCCZControlledPadPatch_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (track : Fin 4 ≃ Bool × Fin 2) (g : Fin 3) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (c : Bool) (keys : RegisterKeys v (8*2))
      (output : RegisterKeys v 4) (other : Pad (Positions v)) (raw : Str),
      f (tup [[c],unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys keys,
        nativePacketKeys output,nativePacketKey other,raw]) =
        if (8*2)*(3*7^v) ≤ raw.length then
          let bits := nativeCCZPauliCorrection g c
          encOpt ((nativeControlledCNOTResult split track π c keys output (fun i => raw.getD i.val false)).map
            fun out => out ++ selfDelim (nativePacketKey (absorbLogicalFrame π other bits.1 bits.2)))
        else [false] := by
  obtain ⟨controlled,hControlled,hc⟩ := nativeControlledCNOTReply_polytime split track
  obtain ⟨applyFrame,hFrame,hf⟩ := nativeAbsorbLogicalFrame_polytime
  obtain ⟨append,hAppend,ha⟩ := appendAcceptedPacketKey_polytime
  obtain ⟨guard,hGuard,hg⟩ := nativeAuthenticatedReplyGuard_polytime (8*2)
  choose field hField hF using (fun j : Fin 7 => tupField_polytime j)
  let payload (w : Str) := tup [field 1 w,field 2 w,field 3 w,field 4 w,field 6 w]
  have hPayload : PolyTimeComputable payload := by
    apply tuple_polytime [field 1,field 2,field 3,field 4,field 6]
    intro f hf'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf'
    rcases hf' with rfl | rfl | rfl | rfl | rfl <;> exact hField _
  let labelKeys (w : Str) := controlled (tup [field 0 w,payload w])
  have hLabelKeys : PolyTimeComputable labelKeys := hControlled.comp ((hField 0).tup2 hPayload)
  let readX (w : Str) := [(nativeCCZPauliCorrection g (w.getD 0 false)).1]
  let readZ (w : Str) := [(nativeCCZPauliCorrection g (w.getD 0 false)).2]
  obtain ⟨bitX,hBitX,hx⟩ := FiniteStateReadout.bounded_polytime 1 readX
  obtain ⟨bitZ,hBitZ,hz⟩ := FiniteStateReadout.bounded_polytime 1 readZ
  let xorArgs (w : Str) := tup [field 1 w,field 2 w,field 5 w,bitX (field 0 w),bitZ (field 0 w)]
  have hXorArgs : PolyTimeComputable xorArgs := by
    apply tuple_polytime [field 1,field 2,field 5,bitX ∘ field 0,bitZ ∘ field 0]
    intro f hf'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf'
    rcases hf' with rfl | rfl | rfl | rfl | rfl
    · exact hField 1
    · exact hField 2
    · exact hField 5
    · exact hBitX.comp (hField 0)
    · exact hBitZ.comp (hField 0)
  let result (w : Str) := append (tup [labelKeys w,applyFrame (xorArgs w)])
  have hResult : PolyTimeComputable result := hAppend.comp (hLabelKeys.tup2 (hFrame.comp hXorArgs))
  refine ⟨fun w => guard (tup [field 1 w,field 6 w,result w]),hGuard.comp (tuple_polytime [field 1,field 6,result] ?_),?_⟩
  · intro f hf'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf'
    rcases hf' with rfl | rfl | rfl
    · exact hField 1
    · exact hField 6
    · exact hResult
  intro v π c keys output other raw
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let a : Fin 7 → Str := ![[c],unary (7^v),perm,nativePacketKeys keys,nativePacketKeys output,nativePacketKey other,raw]
  let w := tup (List.ofFn a)
  let n := (8*2)*(3*7^v)
  have hA (j : Fin 7) : field j w = a j := hF j a
  have h0 : field 0 w = [c] := hA 0
  change guard (tup [field 1 w,field 6 w,result w]) = _
  rw [show field 1 w = unary (7^v) from hA 1,show field 6 w = raw from hA 6,hg]
  by_cases h : n ≤ raw.length
  · rw [if_pos h,if_pos h]
    let data (i : Fin n) := raw.getD i.val false
    have hRaw : List.ofFn data ++ raw.drop n = raw := nativeReply_take_ofFn _ _ h
    have hKeys : labelKeys w = encOpt (nativeControlledCNOTResult split track π c keys output data) := by
      change controlled (tup [field 0 w,tup [field 1 w,field 2 w,field 3 w,field 4 w,field 6 w]]) = _
      rw [h0,hA,hA,hA,hA,hA]
      have hl := hc π c keys output data (raw.drop n)
      rw [hRaw] at hl
      exact hl
    have hPauli : applyFrame (xorArgs w) = nativePacketKey (absorbLogicalFrame π other
        (nativeCCZPauliCorrection g c).1 (nativeCCZPauliCorrection g c).2) := by
      change applyFrame (tup [field 1 w,field 2 w,field 5 w,bitX (field 0 w),bitZ (field 0 w)]) = _
      rw [h0,hA,hA,hA,hx _ (by simp),hz _ (by simp)]
      exact hf π other _ _
    change append (tup [labelKeys w,applyFrame (xorArgs w)]) = _
    rw [hKeys,hPauli,ha]
  · rw [if_neg h,if_neg h]

end QSampVerif
