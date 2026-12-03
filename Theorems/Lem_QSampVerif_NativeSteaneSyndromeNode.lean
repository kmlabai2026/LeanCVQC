import Definitions.QSampVerif_SteaneConcatenation
import Theorems.Lem_QSampVerif_RSPTapeField
import Theorems.Lem_QSampVerif_FiniteStateReadout
import Theorems.Lem_QSampVerif_NativeTemplateStream

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace QSampVerif.Steane

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic
open scoped Matrix

private def bitValue (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem bitValue_word (a : ZMod 2) : bitValue (decide (a = 1)) = a := by decide +revert

private theorem bitValue_eq_one (b : Bool) : decide (bitValue b = 1) = b := by cases b <;> decide

private theorem binaryParityWord (n : ℕ) (w : Fin n → ZMod 2) (a : ZMod 2) :
    (wordStr w).foldl Bool.xor (decide (a = 1)) = decide (a + ∑ i,w i = 1) := by
  have hXor : ∀ x y : ZMod 2, Bool.xor (decide (x = 1)) (decide (y = 1)) = decide (x+y=1) := by decide
  induction n generalizing a with
  | zero => simp [wordStr]
  | succ n ih =>
    simp only [wordStr,List.ofFn_succ,List.foldl_cons,Fin.sum_univ_succ]
    rw [hXor]
    change (wordStr (Fin.tail w)).foldl Bool.xor (decide (a+w 0=1)) = _
    rw [ih (Fin.tail w) (a+w 0),add_assoc]
    rfl

/-- Compute the parity of a measured binary word by one finite-state pass. -/
theorem binaryParity_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ n (w : Fin n → ZMod 2), f (wordStr w) = [decide ((∑ i,w i) = 1)] := by
  let f (w : Str) := [w.foldl Bool.xor false]
  refine ⟨f,FiniteStateReadout.polytime Bool.xor (fun b => [b]) false,?_⟩
  intro n w
  change [(wordStr w).foldl Bool.xor (decide ((0 : ZMod 2) = 1))] = _
  rw [binaryParityWord,zero_add]

/-- Interpret a consecutive report segment in binary, filling missing
positions by zero as in the verifier's message reader. -/
def reportSlice (raw : Str) (start width : ℕ) : Fin width → ZMod 2 :=
  fun i => bitValue (raw.getD (start+i.val) false)

theorem wordStr_reportSlice (raw : Str) (start width : ℕ) :
    wordStr (reportSlice raw start width) = List.ofFn (fun i : Fin width => raw.getD (start+i.val) false) := by
  apply congrArg List.ofFn
  funext i
  exact bitValue_eq_one (raw.getD (start+i.val) false)

theorem reportSlice_wordStr {n : ℕ} (w : Fin n → ZMod 2) : reportSlice (wordStr w) 0 n = w := by
  funext i
  simp only [reportSlice,Nat.zero_add]
  rw [wordStr,List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn,bitValue_word]

/-- The seven parities checked at one internal node of the concatenated
code, indexed by its first report position and the width of each child. -/
def syndromeNodeWord (raw : Str) (start width : ℕ) : Fin 7 → ZMod 2 :=
  fun child => ∑ i, reportSlice raw (start+child.val*width) width i

private theorem syndromeNodeWord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ raw start width,
    f (tup [raw,unary start,unary width]) = wordStr (syndromeNodeWord raw start width) := by
  obtain ⟨read,hRead,hr⟩ := RSPTapeField.read_polytime
  obtain ⟨parity,hParity,hp⟩ := binaryParity_polytime
  obtain ⟨addBlock,hAddBlock,ha⟩ := add (argument (0 : Fin 3)) (mul (argument 1) (argument 2))
  choose outer hOuter hO using (fun i : Fin 2 => tupField_polytime i)
  choose field hField hF using (fun i : Fin 3 => tupField_polytime i)
  let item (i : Fin 3) := field i ∘ outer 0
  have hItem (i : Fin 3) : PolyTimeComputable (item i) := (hField i).comp (hOuter 0)
  let coords (w : Str) := tup [item 1 w,outer 1 w,item 2 w]
  have hCoords : PolyTimeComputable coords := by
    apply tuple_polytime [item 1,outer 1,item 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hItem 1
    · exact hOuter 1
    · exact hItem 2
  let frame := StringTransducers.rewriteBits [] [false] (fun b => [b])
  have hFrame : PolyTimeComputable frame := StringTransducers.rewriteBits_polytime ..
  have hEncode (n : ℕ) : frame (unary n) = encNat n := by
    simp [frame,encNat,unary,StringTransducers.rewriteBits]
  let segment (w : Str) := frame (addBlock (coords w)) ++ (frame (item 2 w) ++ item 0 w)
  have hSegment : PolyTimeComputable segment := (hFrame.comp (hAddBlock.comp hCoords)).append
    ((hFrame.comp (hItem 2)).append (hItem 0))
  let row := parity ∘ read ∘ segment
  have hRow : PolyTimeComputable row := hParity.comp (hRead.comp hSegment)
  obtain ⟨loop,hLoop,h⟩ := NativeTemplateStream.indexedRows_polytime hRow
  let seven := StringTransducers.rewriteBits (unary 7) [] (fun _ => [])
  have hSeven : PolyTimeComputable seven := StringTransducers.rewriteBits_polytime ..
  let ident := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdent : PolyTimeComputable ident := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [ident w,seven w]),hLoop.comp (hIdent.tup2 hSeven),?_⟩
  intro raw start width
  let a : Fin 3 → Str := ![raw,unary start,unary width]
  let input := tup (List.ofFn a)
  have hRowEq (i : ℕ) : row (tup [input,unary i]) = [decide ((∑ j, reportSlice raw (start+i*width) width j) = 1)] := by
    let w := tup [input,unary i]
    have h0 : outer 0 w = input := hO 0 ![input,unary i]
    have h1 : outer 1 w = unary i := hO 1 ![input,unary i]
    have hA (j : Fin 3) : item j w = a j := by
      change field j (outer 0 w) = _
      rw [h0]
      exact hF j a
    have hAddress : addBlock (coords w) = unary (start+i*width) := by
      change addBlock (tup [item 1 w,outer 1 w,item 2 w]) = _
      rw [show item 1 w = unary start from hA 1,h1,show item 2 w = unary width from hA 2]
      exact ha ![start,i,width]
    change parity (read (frame (addBlock (coords w)) ++ (frame (item 2 w) ++ item 0 w))) = _
    rw [hAddress,show item 2 w = unary width from hA 2,hEncode,hEncode,show item 0 w = raw from hA 0,hr,← wordStr_reportSlice,hp]
  have hSevenEq : seven input = unary 7 := by
    have hn : input.flatMap (fun _ => ([] : Str)) = [] := List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
    simp only [seven,StringTransducers.rewriteBits,hn,List.append_nil]
  change loop (tup [ident input,seven input]) = _
  rw [show ident input = input by simp [ident,StringTransducers.rewriteBits],hSevenEq,h]
  rw [List.flatMap_congr (fun i _ => hRowEq i)]
  let b (i : ℕ) := decide ((∑ j, reportSlice raw (start+i*width) width j) = 1)
  change (List.range 7).flatMap (fun i => [b i]) = List.ofFn (fun i : Fin 7 => b i.val)
  rw [← List.map_eq_flatMap]
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]

open Classical in
private theorem baseSyndrome_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ x : Fin 7 → ZMod 2, f (wordStr x) = [decide (x ∈ binDual checkSpace)] := by
  let answer (w : Str) := [decide (checkMatrix *ᵥ (fun i => bitValue (w.getD i.val false)) = 0)]
  obtain ⟨f,hf,h⟩ := FiniteStateReadout.bounded_polytime 7 answer
  refine ⟨f,hf,?_⟩
  intro x
  rw [h _ (by simp [wordStr])]
  have hWord : (fun i : Fin 7 => bitValue ((wordStr x).getD i.val false)) = x := by
    funext i
    rw [show (wordStr x).getD i.val false = decide (x i = 1) by
      rw [wordStr,List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn],bitValue_word]
  change [decide (checkMatrix *ᵥ (fun i => bitValue ((wordStr x).getD i.val false)) = 0)] = _
  rw [hWord,mem_binDual_checkSpace_iff]
  exact congrArg (fun inst : Decidable (checkMatrix *ᵥ x = 0) => [@decide _ inst]) (Subsingleton.elim _ _)

open Classical in
/-- Check the exact Steane syndrome at a single node, for the original
measured word and arbitrary offsets and child widths. -/
theorem syndromeNodeCheck_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ raw start width,
    f (tup [raw,unary start,unary width]) = [decide (syndromeNodeWord raw start width ∈ binDual checkSpace)] := by
  obtain ⟨parities,hParities,hp⟩ := syndromeNodeWord_polytime
  obtain ⟨test,hTest,ht⟩ := baseSyndrome_polytime
  refine ⟨test ∘ parities,hTest.comp hParities,?_⟩
  intro raw start width
  change test (parities (tup [raw,unary start,unary width])) = _
  rw [hp,ht]

end QSampVerif.Steane
