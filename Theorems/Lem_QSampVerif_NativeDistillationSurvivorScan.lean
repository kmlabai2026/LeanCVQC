import Theorems.Lem_QSampVerif_NativeDistillationSurvivorOffsets

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace QSampVerif.Distillation

open Classical QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private abbrev highDigitOK (stride offset width : ℕ) : Prop :=
  offset/width%4 = 0 ∨ offset/width%4 = stride

private theorem badDigit_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ size stride offset width upper,
      f (input (![size,stride,offset,width,upper] : Fin 5 → ℕ)) =
        if width = upper ∧ 4*width ≤ size ∧ ¬highDigitOK stride offset width then [true] else [] := by
  let q (a : Fin 5 → ℕ) := a 2/a 3
  have hq : HasProgram q := UnaryVariableDivision.div (argument 2) (argument 3)
  let d (a : Fin 5 → ℕ) := q a-4*(q a/4)
  have hd : HasProgram d := sub hq (mul (constant 4) (UnaryVariableDivision.div hq (constant 4)))
  let count (a : Fin 5 → ℕ) :=
    if a 3 < a 4 then 0 else if a 4 < a 3 then 0 else if a 0 < 4*a 3 then 0 else
      if d a < 1 then 0 else if d a < a 1 then 1 else if a 1 < d a then 1 else 0
  have hCount : HasProgram count :=
    ifLt (argument 3) (argument 4) (constant 0) (ifLt (argument 4) (argument 3) (constant 0)
      (ifLt (argument 0) (mul (constant 4) (argument 3)) (constant 0)
        (ifLt hd (constant 1) (constant 0) (ifLt hd (argument 1) (constant 1)
          (ifLt (argument 1) hd (constant 1) (constant 0))))))
  obtain ⟨f,hf,h⟩ := hCount
  refine ⟨f,hf,?_⟩
  intro size stride offset width upper
  rw [h]
  have hDigit : offset/width-4*((offset/width)/4) = offset/width%4 := by
    have he := Nat.mod_add_div (offset/width) 4
    omega
  change unary (if width < upper then 0 else if upper < width then 0 else if size < 4*width then 0 else
    if offset/width-4*((offset/width)/4) < 1 then 0 else if offset/width-4*((offset/width)/4) < stride then 1 else
      if stride < offset/width-4*((offset/width)/4) then 1 else 0) = _
  rw [hDigit]
  rcases lt_trichotomy width upper with hLT | hEQ | hGT
  · simp [hLT,Nat.ne_of_lt hLT,unary]
  · subst upper
    by_cases hSize : 4*width ≤ size
    · rcases lt_trichotomy (offset/width%4) stride with hLow | hSame | hHigh
      · by_cases hZero : offset/width%4 = 0
        · simp [highDigitOK,hSize,Nat.not_lt_of_ge hSize,hZero,unary]
        · simp [highDigitOK,hSize,Nat.not_lt_of_ge hSize,hZero,hLow,Nat.ne_of_lt hLow,unary]
      · simp [highDigitOK,hSize,Nat.not_lt_of_ge hSize,hSame,unary]
      · have hZero : offset/width%4 ≠ 0 := by omega
        simp [highDigitOK,hSize,Nat.not_lt_of_ge hSize,hZero,hHigh,Nat.ne_of_gt hHigh,unary]
    · simp [hSize,Nat.lt_of_not_ge hSize,unary]
  · simp [hGT,Nat.not_lt_of_ge hGT.le,Nat.ne_of_gt hGT,unary]

private theorem nilFold_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ w, f w = [w.isEmpty] := by
  let advance (_ _ : Bool) := false
  refine ⟨fun w => [w.foldl advance true],FiniteStateReadout.polytime advance (fun b => [b]) true,?_⟩
  intro w
  have he (l : Str) : l.foldl advance false = false := by
    induction l with
    | nil => rfl
    | cons b bs ih => exact ih
  cases w with
  | nil => rfl
  | cons b bs => exact congrArg (fun a => [a]) (he bs)

private theorem survivorScanBit_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ size stride offset,
      f (input (![size,stride,offset] : Fin 3 → ℕ)) =
        [decide (∀ w ∈ basicTreeWidths size, highDigitOK stride offset w)] := by
  obtain ⟨bad,hBad,hb⟩ := badDigit_polytime
  obtain ⟨power,hPower,hp⟩ := UnaryCeilingPower.polytime 4 4 1 (by decide) (by decide) (by decide)
  obtain ⟨noBad,hNoBad,hn⟩ := nilFold_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let size := field 0 ∘ pair 0
  let stride := field 1 ∘ pair 0
  let offset := field 2 ∘ pair 0
  let inc := StringTransducers.rewriteBits [true] [] (fun b => [b])
  have hInc : PolyTimeComputable inc := StringTransducers.rewriteBits_polytime ..
  let width := inc ∘ pair 1
  have hWidth : PolyTimeComputable width := hInc.comp (hPair 1)
  let args (w : Str) := tup [size w,stride w,offset w,width w,power (width w)]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [size,stride,offset,width,power ∘ width]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (hField 0).comp (hPair 0)
    · exact (hField 1).comp (hPair 0)
    · exact (hField 2).comp (hPair 0)
    · exact hWidth
    · exact hPower.comp hWidth
  obtain ⟨loop,hLoop,h⟩ := NativeTemplateStream.indexedRows_polytime (hBad.comp hArgs)
  let same := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hSame : PolyTimeComputable same := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => noBad (loop (tup [same w,field 0 w])),hNoBad.comp (hLoop.comp (hSame.tup2 (hField 0))),?_⟩
  intro n s o
  let hdr := input (![n,s,o] : Fin 3 → ℕ)
  have hSize : field 0 hdr = unary n := hF 0 ![unary n,unary s,unary o]
  have hSame' : same hdr = hdr := by simp [same,StringTransducers.rewriteBits]
  have hAt (i : ℕ) : (bad ∘ args) (tup [hdr,unary i]) =
      if i+1 = 4^Nat.clog 4 (i+1) ∧ 4*(i+1) ≤ n ∧ ¬highDigitOK s o (i+1) then [true] else [] := by
    let w := tup [hdr,unary i]
    have h0 : pair 0 w = hdr := hP 0 ![hdr,unary i]
    have h1 : pair 1 w = unary i := hP 1 ![hdr,unary i]
    have hN : size w = unary n := (congrArg (field 0) h0).trans hSize
    have hS : stride w = unary s := (congrArg (field 1) h0).trans (hF 1 ![unary n,unary s,unary o])
    have hO : offset w = unary o := (congrArg (field 2) h0).trans (hF 2 ![unary n,unary s,unary o])
    have hW : width w = unary (i+1) := by
      change inc (pair 1 w) = _
      rw [h1]
      simp [inc,StringTransducers.rewriteBits,unary,List.replicate_succ]
    change bad (tup [size w,stride w,offset w,width w,power (width w)]) = _
    rw [hN,hS,hO,hW,hp]
    exact hb n s o (i+1) (4^Nat.clog 4 (i+1))
  change noBad (loop (tup [same hdr,field 0 hdr])) = _
  rw [hSame',hSize,h,List.flatMap_congr (fun i _ => hAt i),hn]
  apply congrArg (fun b => [b])
  apply Bool.eq_iff_iff.mpr
  simp only [List.isEmpty_iff,List.flatMap_eq_nil_iff,decide_eq_true_eq]
  constructor
  · intro hOK w hw
    obtain ⟨hm,hFilter⟩ := List.mem_filter.mp hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    obtain ⟨hPow,hBound⟩ := of_decide_eq_true hFilter
    by_contra hNo
    have hFail := hOK i hi
    rw [if_pos ⟨hPow.symm,hBound,hNo⟩] at hFail
    contradiction
  · intro hOK i hi
    by_cases he : i+1 = 4^Nat.clog 4 (i+1) ∧ 4*(i+1) ≤ n ∧ ¬highDigitOK s o (i+1)
    · have hMem : i+1 ∈ basicTreeWidths n :=
        List.mem_filter.mpr ⟨List.mem_map.mpr ⟨i,hi,rfl⟩,decide_eq_true ⟨he.1.symm,he.2.1⟩⟩
      exact False.elim (he.2.2 (hOK _ hMem))
    · exact if_neg he

/-- Check exactly the base-four digits that contribute to a replayed live
pad. Both lengths passed to the runtime are unary public tree sizes. -/
theorem distillationSurvivorHit_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ height stride offset, 0 < stride → stride < 4 → offset < 4^height →
      f (input (![4^height,stride,offset] : Fin 3 → ℕ)) =
        [decide (offset ∈ distillationSurvivorOffsets stride height)] := by
  obtain ⟨f,hf,h⟩ := survivorScanBit_polytime
  refine ⟨f,hf,?_⟩
  intro height stride offset h0 h4 ho
  rw [h,basicTreeWidths_eq,distillationSurvivorOffsets_eq_scan _ _ h0 h4]
  apply congrArg (fun b => [b])
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,List.mem_filter,List.mem_range,ho,true_and]
  constructor
  · intro hAll l
    exact hAll (4^l.val) (List.mem_map.mpr ⟨l,List.mem_finRange _,rfl⟩)
  · intro hAll w hw
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hw
    exact hAll l

end QSampVerif.Distillation
