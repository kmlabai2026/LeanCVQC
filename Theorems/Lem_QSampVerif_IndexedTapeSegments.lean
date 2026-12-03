import Theorems.Lem_QSampVerif_VerifierPrefixView
import Theorems.Lem_QSampVerif_RSPTapeField
import Theorems.Lem_QSampVerif_NativeTemplateStream

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

/-- Extract disjoint consecutive slices, preserving each segment's public
width. A short input is filled with zeros at the missing positions. -/
def indexedTapeSegments (first : ℕ) (widths : List ℕ) (tape : Str) : List Str :=
  List.ofFn fun j : Fin widths.length =>
    List.ofFn fun i : Fin widths[j] => tape.getD (first+(widths.take j.val).sum+i.val) false

/-- A complete private interval is a Cartesian product of its consecutive
words, including empty words. Uniform bits give independent uniform words. -/
def indexedTapeSeeds : (widths : List ℕ) →
    Qubits widths.sum ≃ ((i : Fin widths.length) → Qubits widths[i])
  | [] => ⟨fun _ i => Fin.elim0 i,fun _ i => Fin.elim0 i,
      fun _ => funext fun i => Fin.elim0 i,fun _ => funext fun i => Fin.elim0 i⟩
  | w::ws => (qubitsAppendEquiv w ws.sum).trans
      (((Equiv.refl (Qubits w)).prodCongr (indexedTapeSeeds ws)).trans
        (Fin.consEquiv (fun i : Fin (w::ws).length => Qubits (w::ws)[i])))

/-- The verifier's literal tape extractor reads the same independently
indexed words after any earlier private tape. -/
theorem indexedTapeSegments_eq_seedWords (widths : List ℕ) (seed : Qubits widths.sum) (earlier : Str) :
    indexedTapeSegments earlier.length widths (earlier ++ List.ofFn seed) =
      List.ofFn (fun i => List.ofFn (indexedTapeSeeds widths seed i)) := by
  induction widths generalizing earlier with
  | nil => rfl
  | cons n ws ih =>
    change Qubits (n+ws.sum) at seed
    let e := qubitsAppendEquiv n ws.sum
    let first := (e seed).1
    let rest := (e seed).2
    have hSeed : seed = Fin.append first rest := (e.symm_apply_apply seed).symm
    have hHead : (List.ofFn fun i : Fin n => (earlier++List.ofFn seed).getD (earlier.length+i.val) false) = List.ofFn first := by
      apply List.ext_getElem
      · simp only [List.length_ofFn]
      · intro i hi hj
        have h : i < n := by simpa only [List.length_ofFn] using hi
        have hIdx : earlier.length+i < (earlier++List.ofFn seed).length := by
          rw [List.length_append,List.length_ofFn]
          omega
        rw [List.getElem_ofFn,List.getElem_ofFn,List.getD_eq_getElem _ _ hIdx,List.getElem_append_right (by omega)]
        have hIndex : earlier.length+i-earlier.length < (List.ofFn seed).length := by
          rw [List.length_ofFn]
          omega
        change (List.ofFn seed)[earlier.length+i-earlier.length]'hIndex = first ⟨i,h⟩
        rw [List.getElem_ofFn]
        exact congrArg seed (Fin.ext (by change earlier.length+i-earlier.length = i; omega))
    have hTail (i : Fin ws.length) (j : Fin ws[i]) :
        (earlier++List.ofFn seed).getD (earlier.length+(n+(ws.take i.val).sum)+j.val) false =
        ((earlier++List.ofFn first)++List.ofFn rest).getD
          ((earlier++List.ofFn first).length+(ws.take i.val).sum+j.val) false := by
      conv_lhs => rw [hSeed,List.ofFn_fin_append,← List.append_assoc]
      rw [List.length_append,List.length_ofFn]
      congr 1
      omega
    unfold indexedTapeSegments
    rw [List.ofFn_succ,List.ofFn_succ]
    have hR : (indexedTapeSeeds (n::ws) seed) =
        Fin.cons (α := fun i : Fin (n::ws).length => Qubits (n::ws)[i]) first (indexedTapeSeeds ws rest) := rfl
    rw [hR]
    change (List.ofFn (fun i : Fin n => (earlier++List.ofFn seed).getD (earlier.length+i.val) false)) :: _ =
      List.ofFn first :: List.ofFn (fun i => List.ofFn (indexedTapeSeeds ws rest i))
    rw [hHead]
    congr 1
    calc
      _ = indexedTapeSegments (earlier++List.ofFn first).length ws ((earlier++List.ofFn first)++List.ofFn rest) := by
        unfold indexedTapeSegments
        congr 1
        funext i
        congr 1
        funext j
        exact hTail i j
      _ = _ := ih rest (earlier++List.ofFn first)

private theorem unary_sum (numbers : List ℕ) :
    (numbers.map unary).flatten = unary numbers.sum := by
  induction numbers with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons,List.flatten_cons,ih,List.sum_cons]
    exact (List.replicate_add i is.sum true).symm

/-- Split a tape at the sum of the preceding widths in each indexed row.
The same extractor therefore works on the verifier's full private tape. -/
theorem indexedTapeSegments_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ first widths tape,
      f (tup [unary first,tup (widths.map unary),tape,unary widths.length]) =
        tup (indexedTapeSegments first widths tape) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨take,hTake,ht⟩ := tuplePrefix_polytime
  obtain ⟨read,hRead,hr⟩ := RSPTapeField.read_polytime
  choose outer hOuter hO using (fun i : Fin 2 => tupField_polytime i)
  choose inner hInner hI using (fun i : Fin 4 => tupField_polytime i)
  let field (j : Fin 4) := inner j ∘ outer 0
  have hField (j : Fin 4) : PolyTimeComputable (field j) := (hInner j).comp (hOuter 0)
  let prefixSize (w : Str) := StringTransducers.unpackTuple (take (tup [field 1 w,outer 1 w]))
  have hPrefix : PolyTimeComputable prefixSize :=
    StringTransducers.unpackTuple_polytime.comp (hTake.comp ((hField 1).tup2 (hOuter 1)))
  let width (w : Str) := lookup (tup [outer 1 w,field 1 w])
  have hWidth : PolyTimeComputable width := hLookup.comp ((hOuter 1).tup2 (hField 1))
  let finish := StringTransducers.rewriteBits [] [false] (fun b => [b])
  have hFinish : PolyTimeComputable finish := StringTransducers.rewriteBits_polytime ..
  let emit (w : Str) := selfDelim (read (finish (field 0 w ++ prefixSize w) ++ (finish (width w) ++ field 2 w)))
  have hEmit : PolyTimeComputable emit := StringTransducers.selfDelim_polytime.comp
    (hRead.comp ((hFinish.comp ((hField 0).append hPrefix)).append ((hFinish.comp hWidth).append (hField 2))))
  obtain ⟨map,hMap,hm⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  let ident := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdent : PolyTimeComputable ident := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => map (tup [ident w,inner 3 w]),hMap.comp (hIdent.tup2 (hInner 3)),?_⟩
  intro first widths tape
  let bank := tup (widths.map unary)
  let a : Fin 4 → Str := ![unary first,bank,tape,unary widths.length]
  let request := tup (List.ofFn a)
  have hEach (j : Fin widths.length) :
      emit (tup [request,unary j.val]) =
        selfDelim (List.ofFn fun i : Fin widths[j] => tape.getD (first+(widths.take j.val).sum+i.val) false) := by
    let w := tup [request,unary j.val]
    have h0 : outer 0 w = request := hO 0 ![request,unary j.val]
    have h1 : outer 1 w = unary j.val := hO 1 ![request,unary j.val]
    have hF (i : Fin 4) : field i w = a i := by
      change inner i (outer 0 w) = _
      rw [h0]
      exact hI i a
    have hSum : prefixSize w = unary (widths.take j.val).sum := by
      change StringTransducers.unpackTuple (take (tup [field 1 w,outer 1 w])) = _
      rw [show field 1 w = bank from hF 1,h1]
      rw [show bank = tup (widths.map unary) from rfl,ht _ _ (by simpa only [List.length_map] using j.isLt.le),
        StringTransducers.unpackTuple_tup,← List.map_take,unary_sum]
    have hN : width w = unary widths[j] := by
      change lookup (tup [outer 1 w,field 1 w]) = _
      rw [h1,show field 1 w = bank from hF 1]
      rw [show bank = tup (widths.map unary) from rfl,hl _ _ (by simpa only [List.length_map] using j.isLt),List.getElem_map]
      rfl
    have hClose (n : ℕ) : finish (unary n) = encNat n := by simp [finish,StringTransducers.rewriteBits,encNat,unary]
    have hAddress : finish (field 0 w ++ prefixSize w) = encNat (first+(widths.take j.val).sum) := by
      rw [show field 0 w = unary first from hF 0,hSum,
        show unary first ++ unary (widths.take j.val).sum = unary (first+(widths.take j.val).sum) from
          (List.replicate_add first _ true).symm,hClose]
    change selfDelim (read (finish (field 0 w ++ prefixSize w) ++ (finish (width w) ++ field 2 w))) = _
    rw [hAddress,hN,hClose,show field 2 w = tape from hF 2,hr]
  change map (tup [ident request,inner 3 request]) = _
  rw [show ident request = request by simp [ident,StringTransducers.rewriteBits],
    show inner 3 request = unary widths.length from hI 3 a,hm,← TicketRows.finRange_values,List.flatMap_map]
  rw [List.flatMap_congr (fun j _ => hEach j)]
  simp only [indexedTapeSegments,tup,List.ofFn_eq_map,List.flatMap_map]

end QSampVerif
