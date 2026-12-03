import Theorems.Lem_QSampVerif_NativeSteaneSyndromeNode
import Theorems.Lem_QSampVerif_UnaryTupleLookup

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Read the original raw outcome address and remove the matching
ciphertext-frame bit at that address, before interpreting the result as
a plaintext data or trap coordinate. -/
theorem permutedPauliReport_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n m : ℕ} (perm : Fin n → Fin m) (raw pad : Fin m → ZMod 2),
      f (tup [wireList (List.ofFn perm),wordStr raw,wordStr pad,unary n]) =
        wordStr (fun i => raw (perm i)+pad (perm i)) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨read,hRead,hr⟩ := RSPTapeField.read_polytime
  obtain ⟨xorBit,hXorBit,hx⟩ := FiniteStateReadout.bounded_polytime 2
    (fun w => [Bool.xor (w.getD 0 false) (w.getD 1 false)])
  choose outer hOuter hO using (fun i : Fin 2 => tupField_polytime i)
  choose field hField hF using (fun i : Fin 4 => tupField_polytime i)
  let item (i : Fin 4) := field i ∘ outer 0
  have hItem (i : Fin 4) : PolyTimeComputable (item i) := (hField i).comp (hOuter 0)
  let atPos (w : Str) := lookup (tup [outer 1 w,item 0 w])
  have hAtPos : PolyTimeComputable atPos := hLookup.comp ((hOuter 1).tup2 (hItem 0))
  let addr := StringTransducers.rewriteBits [] ([false] ++ encNat 1) (fun b => [b])
  have hAddr : PolyTimeComputable addr := StringTransducers.rewriteBits_polytime ..
  let matchBit (i : Fin 4) (w : Str) := read (addr (atPos w) ++ item i w)
  have hMatchBit (i : Fin 4) : PolyTimeComputable (matchBit i) := hRead.comp ((hAddr.comp hAtPos).append (hItem i))
  let row (w : Str) := xorBit (matchBit 1 w ++ matchBit 2 w)
  have hRow : PolyTimeComputable row := hXorBit.comp ((hMatchBit 1).append (hMatchBit 2))
  obtain ⟨loop,hLoop,h⟩ := NativeTemplateStream.indexedRows_polytime hRow
  let ident := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdent : PolyTimeComputable ident := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [ident w,field 3 w]),hLoop.comp (hIdent.tup2 (hField 3)),?_⟩
  intro n m perm raw pad
  let address := (List.ofFn perm).map (fun j => unary j.val)
  let a : Fin 4 → Str := ![tup address,wordStr raw,wordStr pad,unary n]
  let input := tup (List.ofFn a)
  let y (i : Fin n) := decide (raw (perm i)+pad (perm i) = 1)
  have hRowEq (i : ℕ) (hi : i < n) : row (tup [input,unary i]) = [y ⟨i,hi⟩] := by
    let j : Fin n := ⟨i,hi⟩
    let w := tup [input,unary i]
    have hA (k : Fin 4) : item k w = a k := by
      change field k (outer 0 w) = _
      rw [show outer 0 w = input from hO 0 ![input,unary i]]
      exact hF k a
    have hAt : atPos w = unary (perm j).val := by
      change lookup (tup [outer 1 w,item 0 w]) = _
      rw [show outer 1 w = unary i from hO 1 ![input,unary i],show item 0 w = tup address from hA 0,
        hl _ _ (by simpa only [address,List.length_map,List.length_ofFn] using hi)]
      simp only [address,List.getElem_map,List.getElem_ofFn,j]
    have hAddrEq : addr (atPos w) = encNat (perm j).val ++ encNat 1 := by
      rw [hAt]
      simp [addr,encNat,unary,StringTransducers.rewriteBits,List.append_assoc]
    have hBitAt (k : Fin 4) (d : Fin m → ZMod 2) (hk : item k w = wordStr d) :
        matchBit k w = [decide (d (perm j) = 1)] := by
      change read (addr (atPos w) ++ item k w) = _
      rw [hAddrEq,hk,List.append_assoc,hr,List.ofFn_succ,List.ofFn_zero]
      rw [show (perm j).val+(0 : Fin 1).val = (perm j).val from Nat.add_zero _,
        show (wordStr d).getD (perm j).val false = decide (d (perm j) = 1) by
          rw [wordStr,List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]]
    change xorBit (matchBit 1 w ++ matchBit 2 w) = _
    rw [hBitAt 1 raw (hA 1),hBitAt 2 pad (hA 2),hx _ (by simp)]
    have he : ∀ b c : ZMod 2, Bool.xor (decide (b = 1)) (decide (c = 1)) = decide (b+c = 1) := by decide
    exact congrArg (fun b => [b]) (he (raw (perm j)) (pad (perm j)))
  change loop (tup [ident input,field 3 input]) = List.ofFn y
  rw [show ident input = input by simp [ident,StringTransducers.rewriteBits],show field 3 input = unary n from hF 3 a,h]
  let pickBit (i : ℕ) := (List.ofFn y).getD i false
  have hRowList : ((List.range n).flatMap fun i => row (tup [input,unary i])) = (List.range n).map pickBit := by
    rw [List.map_eq_flatMap]
    apply List.flatMap_congr
    intro i hi
    have hi' := List.mem_range.mp hi
    rw [hRowEq i hi']
    change [y ⟨i,hi'⟩] = [(List.ofFn y).getD i false]
    rw [List.getD_eq_getElem _ _ (by simp [hi']),List.getElem_ofFn]
  change ((List.range n).flatMap fun i => row (tup [input,unary i])) = List.ofFn y
  rw [hRowList]
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    rw [List.getElem_map,List.getElem_range]
    change (List.ofFn y).getD i false = _
    exact List.getD_eq_getElem _ _ hi'

end QSampVerif
