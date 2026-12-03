import Theorems.Lem_QSampVerif_NativeSteaneDecoder

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.Steane

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic Classical
open scoped Matrix

/-- Strict logical X and Z readout use the same check space and parity.
The implementation checks every concatenated syndrome before decoding. -/
theorem strictSteaneReadout_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v (w : Fin (7^v) → ZMod 2),
    f (tup [unary (7^v),wordStr w]) = encOptBool (strictDecZ (checks v) w) ∧
    f (tup [unary (7^v),wordStr w]) = encOptBool (strictDecX (checks v) w) := by
  obtain ⟨syndrome,hSyndrome,hs⟩ := concatenatedSyndromeCheck_polytime
  obtain ⟨parity,hParity,hp⟩ := binaryParity_polytime
  obtain ⟨pick,hPick,hk⟩ := unaryTupleLookup_polytime
  obtain ⟨bit,hBit,hb⟩ := FiniteStateReadout.bounded_polytime 1 (fun w => unary (w.getD 0 false).toNat)
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let testArgs (w : Str) := tup [field 1 w,zero w,field 0 w]
  have hTestArgs : PolyTimeComputable testArgs := by
    apply tuple_polytime [field 1,zero,field 0]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 1
    · exact hZero
    · exact hField 0
  let index := bit ∘ syndrome ∘ testArgs
  have hIndex : PolyTimeComputable index := hBit.comp (hSyndrome.comp hTestArgs)
  let reject := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hReject : PolyTimeComputable reject := StringTransducers.rewriteBits_polytime ..
  let prefixTrue := StringTransducers.rewriteBits [true] [] (fun x => [x])
  have hPrefixTrue : PolyTimeComputable prefixTrue := StringTransducers.rewriteBits_polytime ..
  let accept := prefixTrue ∘ parity ∘ field 1
  have hAccept : PolyTimeComputable accept := hPrefixTrue.comp (hParity.comp (hField 1))
  refine ⟨fun w => pick (tup [index w,tup [reject w,accept w]]),hPick.comp (hIndex.tup2 (hReject.tup2 hAccept)),?_⟩
  intro v x
  let data := wordStr x
  let n := 7^v
  let w := tup [unary n,data]
  have h0 : field 0 w = unary n := hF 0 ![unary n,data]
  have h1 : field 1 w = data := hF 1 ![unary n,data]
  let ok : Bool := decide (x ∈ binDual (checks v))
  let b : Bool := decide ((∑ i,x i) = 1)
  have hEmpty : w.flatMap (fun _ => ([] : Str)) = [] := List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
  have hZeroEq : zero w = unary 0 := by simp [zero,StringTransducers.rewriteBits,hEmpty,unary]
  have hTest : syndrome (testArgs w) = [ok] := by
    change syndrome (tup [field 1 w,zero w,field 0 w]) = _
    rw [h1,hZeroEq,h0,show data = wordStr x from rfl,show n = 7^v from rfl,hs,reportSlice_wordStr]
  have hIndexEq : index w = unary ok.toNat := by
    change bit (syndrome (testArgs w)) = _
    rw [hTest,hb _ (by simp)]
    rfl
  have hRejectEq : reject w = [false] := by simp [reject,StringTransducers.rewriteBits,hEmpty]
  have hRead : accept w = [true,b] := by
    change prefixTrue (parity (field 1 w)) = _
    rw [h1,show data = wordStr x from rfl,hp]
    rfl
  have hCode : (fun _ : Fin (7^v) => (1 : ZMod 2)) ⬝ᵥ x = ∑ i,x i := by simp only [dotProduct,one_mul]
  have hDecode : pick (tup [index w,tup [reject w,accept w]]) = encOptBool (strictDecZ (checks v) x) := by
    rw [hIndexEq,hRejectEq,hRead]
    unfold strictDecZ
    by_cases hv : x ∈ binDual (checks v)
    · have hAll : ∀ u ∈ checks v, u ⬝ᵥ x = 0 := hv
      rw [if_pos hAll,hCode,show ok = true from decide_eq_true hv]
      exact hk [[false],[true,b]] 1 (by change 1 < 2; decide)
    · have hAll : ¬∀ u ∈ checks v, u ⬝ᵥ x = 0 := hv
      rw [if_neg hAll,show ok = false from decide_eq_false hv]
      exact hk [[false],[true,b]] 0 (by change 0 < 2; decide)
  exact ⟨hDecode,hDecode⟩

end QSampVerif.Steane
