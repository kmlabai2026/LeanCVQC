import Theorems.Lem_QSampVerif_NativeTemplateStream

set_option autoImplicit false

namespace QSampVerif.NativeActiveWires

open QAlgorithms.Complexity

/-- The exactly ordered indices of the one bits in a finite input word. -/
def addresses (bits : Str) : List ℕ :=
  (List.range bits.length).filter (fun i => bits.getD i false)

theorem filter_ambient (bits : Str) (n : ℕ) (hLen : bits.length ≤ n) :
    (List.range n).filter (fun i => bits.getD i false) = addresses bits := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hLen
  rw [List.range_add, List.filter_append, addresses]
  have hTail : ((List.range extra).map (bits.length + ·)).filter (fun i => bits.getD i false) = [] := by
    apply List.filter_eq_nil_iff.mpr
    rintro j hj
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
    simp
  rw [hTail, List.append_nil]

/-- Uniformly translate a literal bit pattern to the self-delimiting unary
addresses at which an X gate must be emitted. -/
theorem addresses_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ bits : Str,
      f bits = tup ((addresses bits).map unary) := by
  obtain ⟨word, hWord, hw⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨atIndex, hAtIndex, ha⟩ := TupleFieldEmitter.extractField_polytime 1
  obtain ⟨select, hSelect, hs⟩ := TranscriptFieldSelector.extractFieldWithIndex_polytime
  let close := TicketWordAssembly.affineField 1 0
  have hClose : PolyTimeComputable close := TicketWordAssembly.affineField_polytime 1 0
  have hClosed (i : ℕ) : close (unary i) = encNat i := by simp [close, TicketWordAssembly.affineField_spec]
  let keep := fun w => select (close (atIndex w) ++ word w)
  have hKeep : PolyTimeComputable keep := hSelect.comp ((hClose.comp hAtIndex).append hWord)
  let branch := fun w => tup [[], selfDelim (atIndex w)]
  have hEmpty : PolyTimeComputable (fun _ : Str => []) := by
    convert StringTransducers.rewriteBits_polytime [] [] (fun _ => []) using 1
    funext w
    simp [StringTransducers.rewriteBits]
  have hBranch : PolyTimeComputable branch := hEmpty.tup2 (StringTransducers.selfDelim_polytime.comp hAtIndex)
  let row := fun w => select (keep w ++ branch w)
  have hRow : PolyTimeComputable row := hSelect.comp (hKeep.append hBranch)
  obtain ⟨loop, hLoop, hl⟩ := NativeTemplateStream.indexedRows_polytime hRow
  let flag (b : Bool) := encNat (if b then 1 else 0)
  let flags := StringTransducers.rewriteBits [] [] (fun b => selfDelim (flag b))
  let count := StringTransducers.rewriteBits [] [] (fun _ => [true])
  have hFlags (bits : Str) : flags bits = tup (bits.map flag) := by
    simp [flags, StringTransducers.rewriteBits, tup, List.flatMap_map]
  have hCount (bits : Str) : count bits = unary bits.length := by
    induction bits with
    | nil => rfl
    | cons b bits ih =>
      change true :: count bits = List.replicate (bits.length + 1) true
      rw [ih, List.replicate_succ]
      rfl
  refine ⟨fun bits => loop (tup [flags bits, count bits]),
    hLoop.comp ((StringTransducers.rewriteBits_polytime ..).tup2 (StringTransducers.rewriteBits_polytime ..)), ?_⟩
  intro bits
  change loop (tup [flags bits, count bits]) = _
  rw [hCount, hl]
  have hEmit (i : ℕ) (hi : i < bits.length) :
      row (tup [flags bits, unary i]) = if bits.getD i false then selfDelim (unary i) else [] := by
    let w := tup [flags bits, unary i]
    have hW : word w = flags bits := by simpa [w, tup] using hw [] rfl (flags bits) (selfDelim (unary i))
    have hI : atIndex w = unary i := by simpa [w, tup] using ha [flags bits] rfl (unary i) []
    have hBit : keep w = flag (bits.getD i false) := by
      change select (close (atIndex w) ++ word w) = _
      rw [hW, hI, hClosed, hFlags]
      let vals := bits.map flag
      have hi' : i < vals.length := by simpa [vals] using hi
      have hLen : (vals.take i).length = i := by simp [Nat.min_eq_left hi'.le]
      have hSplit : vals = vals.take i ++ vals[i] :: vals.drop (i + 1) := by
        rw [← List.drop_eq_getElem_cons hi', List.take_append_drop]
      change select (encNat i ++ tup vals) = _
      conv_lhs => rw [hSplit]
      rw [tup, List.flatMap_append, List.flatMap_cons]
      change select (encNat i ++ (tup (vals.take i) ++ (selfDelim vals[i] ++ tup (vals.drop (i + 1))))) = _
      have hSpec := hs (vals.take i) vals[i] (tup (vals.drop (i + 1)))
      rw [hLen, List.append_assoc] at hSpec
      rw [hSpec]
      simp only [vals, List.getElem_map, List.getD_eq_getElem _ _ hi]
    change select (keep w ++ tup [[], selfDelim (atIndex w)]) = _
    rw [hI, hBit]
    cases hb : bits.getD i false
    · simpa [flag, hb, tup] using hs [] [] (selfDelim (selfDelim (unary i)))
    · simpa [flag, hb, tup, List.append_assoc] using hs [[]] (selfDelim (unary i)) []
  have hRows := List.flatMap_congr (l := List.range bits.length)
    (f := fun i => row (tup [flags bits, unary i]))
    (g := fun i => if bits.getD i false then selfDelim (unary i) else [])
    (fun i hi => hEmit i (List.mem_range.mp hi))
  rw [hRows]
  unfold addresses
  generalize List.range bits.length = entries
  induction entries with
  | nil => rfl
  | cons i is ih =>
    cases h : bits.getD i false
    · simp only [List.flatMap_cons, List.filter_cons, h, Bool.false_eq_true, if_false, List.nil_append, ih]
    · simp only [List.flatMap_cons, List.filter_cons, h, ih]
      rfl

end QSampVerif.NativeActiveWires
