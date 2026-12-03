import Theorems.Lem_QSampVerif_NativeTrapReportReadout
import Theorems.Lem_QSampVerif_MBQCOutputRecords

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.TrapCode

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic PauliBinary

private theorem trapBinAddress_slice {v : ℕ} (π : Equiv.Perm (Positions v)) (bin : Fin 3) :
    ((List.ofFn (flatTrapPermutation π)).drop (bin.val*7^v)).take (7^v) = List.ofFn (trapBinAddress π bin) := by
  let n := 7^v
  let addresses := List.ofFn (flatTrapPermutation π)
  change ((addresses.drop (bin.val*n)).take n) = _
  have hSize : bin.val*n+n ≤ addresses.length := by
    rw [show addresses.length = 3*n from List.length_ofFn,← Nat.succ_mul]
    exact Nat.mul_le_mul_right n bin.isLt
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,List.length_ofFn]
    omega
  · intro i hi hi'
    rw [List.getElem_take,List.getElem_drop]
    dsimp only [addresses]
    rw [List.getElem_ofFn,List.getElem_ofFn]
    have hiN : i < n := by simpa only [List.length_ofFn] using hi'
    have hFit : bin.val*n+i < 3*n := by
      have h := hSize
      simp only [addresses,List.length_ofFn] at h
      exact lt_of_lt_of_le (Nat.add_lt_add_left hiN _) h
    change flatTrapPermutation π ⟨bin.val*n+i,_⟩ = trapBinAddress π bin ⟨i,_⟩
    have he : (⟨bin.val*n+i,hFit⟩ : Fin (3*7^v)) = finProdFinEquiv (bin,⟨i,hiN⟩) := by
      apply Fin.ext
      change bin.val*n+i = i+n*bin.val
      ac_rfl
    rw [he]
    simp [flatTrapPermutation,trapBinAddress]

/-- Extract exactly one bin's addresses from the full private permutation
chart used by the verifier throughout authenticated evaluation. -/
theorem trapBinAddress_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ v (π : Equiv.Perm (Positions v)) (bin : Fin 3),
      f (tup [wireList (List.ofFn (flatTrapPermutation π)),unary (7^v),unary bin.val]) =
        wireList (List.ofFn (trapBinAddress π bin)) := by
  obtain ⟨slice,hSlice,hs⟩ := framedListSlice_polytime
  obtain ⟨mulWidth,hMulWidth,hm⟩ := mul (argument (0 : Fin 2)) (argument 1)
  choose field hField hF using (fun i : Fin 3 => tupField_polytime i)
  let offset (w : Str) := mulWidth (tup [field 2 w,field 1 w])
  have hOffset : PolyTimeComputable offset := hMulWidth.comp ((hField 2).tup2 (hField 1))
  refine ⟨fun w => slice (tup [tup [field 0 w,offset w],field 1 w]),
    hSlice.comp (((hField 0).tup2 hOffset).tup2 (hField 1)),?_⟩
  intro v π bin
  let n := 7^v
  let table := List.ofFn (flatTrapPermutation π)
  let encoded := table.map (fun j => unary j.val)
  let w := tup [wireList table,unary n,unary bin.val]
  have h0 : field 0 w = tup encoded := hF 0 ![wireList table,unary n,unary bin.val]
  have h1 : field 1 w = unary n := hF 1 ![wireList table,unary n,unary bin.val]
  have h2 : field 2 w = unary bin.val := hF 2 ![wireList table,unary n,unary bin.val]
  have hStart : offset w = unary (bin.val*n) := by
    change mulWidth (tup [field 2 w,field 1 w]) = _
    rw [h2,h1]
    exact hm ![bin.val,n]
  have hFit : bin.val*n+n ≤ encoded.length := by
    rw [show encoded.length = 3*n by simp only [encoded,table,List.length_map,List.length_ofFn]; rfl, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right n bin.isLt
  change slice (tup [tup [field 0 w,offset w],field 1 w]) = _
  rw [h0,h1,hStart,hs _ _ _ hFit]
  rw [show encoded = table.map (fun j => unary j.val) from rfl,← List.map_drop,← List.map_take,trapBinAddress_slice]
  rfl

private def MeasurementBasis.ordinal : MeasurementBasis → ℕ
  | .z => 0
  | .x => 1

/-- A physical readout request with both original Pauli masks and the
shared permutation chart. -/
def nativeTrapReadoutRequest (v : ℕ) (B : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (pad : Pad (Positions v)) (raw : Report v) : Str :=
  tup [unary (7^v),unary B.ordinal,wireList (List.ofFn (flatTrapPermutation π)),wordStr (flatTrapReport raw),
    tup [wordStr (flatTrapReport pad.x),wordStr (flatTrapReport pad.z)]]

/-- Check an original physical report using the complete shared
permutation chart and the original X and Z Pauli masks. -/
theorem nativeTrapReportFromPermutation_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ v (B : MeasurementBasis) (π : Equiv.Perm (Positions v)) (pad : Pad (Positions v)) (raw : Report v),
      f (nativeTrapReadoutRequest v B π pad raw) = encOptBool (B.decode v π pad raw) := by
  obtain ⟨bins,hBins,hb⟩ := trapBinAddress_polytime
  obtain ⟨decode,hDecode,hd⟩ := nativeTrapReportReadout_polytime
  obtain ⟨pick,hPick,hk⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun i : Fin 5 => tupField_polytime i)
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let inc := StringTransducers.rewriteBits [true] [] (fun b => [b])
  have hInc : PolyTimeComputable inc := StringTransducers.rewriteBits_polytime ..
  let table (f : Str → Str) (w : Str) := bins (tup [field 2 w,field 0 w,f w])
  have hTable {f : Str → Str} (hf : PolyTimeComputable f) : PolyTimeComputable (table f) := by
    apply hBins.comp
    apply tuple_polytime [field 2,field 0,f]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hField 2
    · exact hField 0
    · exact hf
  let traps := table (inc ∘ field 1)
  have hTraps : PolyTimeComputable traps := hTable (hInc.comp (hField 1))
  let mask (w : Str) := pick (tup [field 1 w,field 4 w])
  have hMask : PolyTimeComputable mask := hPick.comp ((hField 1).tup2 (hField 4))
  let args (w : Str) := tup [field 0 w,table zero w,traps w,field 3 w,mask w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 0,table zero,traps,field 3,mask]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hTable hZero
    · exact hTraps
    · exact hField 3
    · exact hMask
  refine ⟨decode ∘ args,hDecode.comp hArgs,?_⟩
  intro v B π pad raw
  let n := 7^v
  let whole := wireList (List.ofFn (flatTrapPermutation π))
  let reports := wordStr (flatTrapReport raw)
  let masks := [wordStr (flatTrapReport pad.x),wordStr (flatTrapReport pad.z)]
  let a : Fin 5 → Str := ![unary n,unary B.ordinal,whole,reports,tup masks]
  let w := tup (List.ofFn a)
  have hA (i : Fin 5) : field i w = a i := hF i a
  have hWidth : field 0 w = unary n := hA 0
  have hWord : field 2 w = whole := hA 2
  have hBasis : field 1 w = unary B.ordinal := hA 1
  have hZeroEq : zero w = unary 0 := by
    have he : w.flatMap (fun _ => ([] : Str)) = [] := List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
    simp only [zero,StringTransducers.rewriteBits,he,List.append_nil]
    rfl
  have hData : table zero w = wireList (List.ofFn (trapBinAddress π 0)) := by
    change bins (tup [field 2 w,field 0 w,zero w]) = _
    rw [hWord,hWidth,hZeroEq]
    exact hb v π 0
  have hTrapEq : traps w = wireList (List.ofFn (trapBinAddress π B.trapSlot)) := by
    change bins (tup [field 2 w,field 0 w,inc (field 1 w)]) = _
    have hi : inc (field 1 w) = unary B.trapSlot.val := by
      rw [hBasis]
      cases B <;> rfl
    rw [hWord,hWidth,hi]
    exact hb v π B.trapSlot
  have hMaskEq : mask w = wordStr (flatTrapReport (B.flipMask pad)) := by
    change pick (tup [field 1 w,field 4 w]) = _
    rw [hBasis,show field 4 w = tup masks from hA 4,hk _ _ (by cases B <;> simp [masks,MeasurementBasis.ordinal])]
    cases B <;> rfl
  change decode (tup [field 0 w,table zero w,traps w,field 3 w,mask w]) = _
  rw [hWidth,hData,hTrapEq,show field 3 w = reports from hA 3,hMaskEq]
  exact hd v B π pad raw

end QSampVerif.TrapCode
