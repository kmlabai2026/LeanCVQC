import Theorems.Lem_QSampVerif_ProtocolPreparationCoinWidths

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Read one run's private order bit, the priority words, and the colors
from its fixed contiguous interval. -/
theorem preparationRunTapeFields_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ k ell bits (raw : Str),
      let n := k.copies ell
      let tape := preparationRunTapeFromWord k ell bits raw
      f (tup [unary n,unary bits,raw]) =
        tup [[tape.order],List.ofFn tape.priorities,List.ofFn tape.colors] := by
  obtain ⟨read,hRead,hr⟩ := RSPTapeField.read_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let m := argument (0 : Fin 2)
  obtain ⟨amount,hAmount,ha⟩ := mul m (add (mul (constant 2) m) (argument 1))
  let priorityLength (w : Str) := amount (tup [field 0 w,field 1 w])
  have hPriorityLength : PolyTimeComputable priorityLength := hAmount.comp ((hField 0).tup2 (hField 1))
  let close := StringTransducers.rewriteBits [] [false] (fun b => [b])
  have hClose : PolyTimeComputable close := StringTransducers.rewriteBits_polytime ..
  let tag (w : Str) := read (encNat 0 ++ (encNat 1 ++ field 2 w))
  have hTag : PolyTimeComputable tag :=
    hRead.comp ((StringTransducers.prepend_polytime (encNat 0 ++ encNat 1)).comp (hField 2))
  let priorities (w : Str) := read (encNat 1 ++ (close (priorityLength w) ++ field 2 w))
  have hPriorities : PolyTimeComputable priorities :=
    hRead.comp ((StringTransducers.prepend_polytime (encNat 1)).comp
      ((hClose.comp hPriorityLength).append (hField 2)))
  let colors (w : Str) := read (close (true :: priorityLength w) ++ (close (field 0 w) ++ field 2 w))
  have hColors : PolyTimeComputable colors :=
    hRead.comp ((hClose.comp ((StringTransducers.prepend_polytime [true]).comp hPriorityLength)).append
      ((hClose.comp (hField 0)).append (hField 2)))
  refine ⟨fun w => tup [tag w,priorities w,colors w],?_,?_⟩
  · apply tuple_polytime [tag,priorities,colors]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hTag
    · exact hPriorities
    · exact hColors
  · intro k ell bits raw n tape
    let w := tup [unary n,unary bits,raw]
    let p := n*(2*n+bits)
    have h0 : field 0 w = unary n := hF 0 ![unary n,unary bits,raw]
    have h1 : field 1 w = unary bits := hF 1 ![unary n,unary bits,raw]
    have h2 : field 2 w = raw := hF 2 ![unary n,unary bits,raw]
    have hP : priorityLength w = unary p := by
      change amount (tup [field 0 w,field 1 w]) = _
      rw [h0,h1]
      exact ha ![n,bits]
    have hCloseEq (a : ℕ) : close (unary a) = encNat a := by simp [close,StringTransducers.rewriteBits,encNat,unary]
    have hTagEq : tag w = [tape.order] := by
      change read (encNat 0 ++ (encNat 1 ++ field 2 w)) = _
      rw [h2,hr]
      rfl
    have hPriorEq : priorities w = List.ofFn tape.priorities := by
      change read (encNat 1 ++ (close (priorityLength w) ++ field 2 w)) = _
      rw [hP,h2,hCloseEq,hr]
      rfl
    have hColorEq : colors w = List.ofFn tape.colors := by
      change read (close (true :: priorityLength w) ++ (close (field 0 w) ++ field 2 w)) = _
      rw [hP,h0,h2,show true :: unary p = unary (p+1) from List.replicate_succ.symm,hCloseEq,hCloseEq,hr]
      apply congrArg List.ofFn
      funext i
      change raw.getD ((p+1)+i.val) false = raw.getD ((1+p)+i.val) false
      rw [Nat.add_comm p 1]
    change tup [tag w,priorities w,colors w] = _
    rw [hTagEq,hPriorEq,hColorEq]

end QSampVerif
