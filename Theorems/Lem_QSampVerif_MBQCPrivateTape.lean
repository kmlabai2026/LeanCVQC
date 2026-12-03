import Theorems.Lem_QSampVerif_RSPTapeField
import Theorems.Lem_QSampVerif_HonestSourceEvalPacket
import Theorems.Lem_QSampVerif_UnaryTupleArithmetic

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

def mbqcKeyTape (tape : Str) (sourceBits vertices : ℕ) : Str :=
  List.ofFn fun i : Fin (4*vertices) => tape.getD (sourceBits+i.val) false

def mbqcMaskTape (tape : Str) (sourceBits vertices : ℕ) : Str :=
  List.ofFn fun i : Fin vertices => tape.getD (sourceBits+4*vertices+i.val) false

/-- The source retains its original tape prefix. The next four bits per
vertex give the initial pad seeds, and the following bits give the sweep masks. -/
theorem mbqcPrivateTape_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (sourceBits vertices : ℕ) (tape : Str),
      f (tup [unary sourceBits,unary vertices,tape]) =
        tup [mbqcKeyTape tape sourceBits vertices,mbqcMaskTape tape sourceBits vertices] := by
  obtain ⟨read,hRead,hr⟩ := RSPTapeField.read_polytime
  obtain ⟨four,hFour,hf⟩ := mul (constant 4) (argument (0 : Fin 1))
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let close := StringTransducers.rewriteBits [] [false] (fun b => [b])
  have hClose : PolyTimeComputable close := StringTransducers.rewriteBits_polytime ..
  let keyLen := four ∘ selfDelim ∘ field 1
  have hKeyLen : PolyTimeComputable keyLen := hFour.comp (StringTransducers.selfDelim_polytime.comp (hField 1))
  let keyData (w : Str) := read (close (field 0 w) ++ (close (keyLen w) ++ field 2 w))
  have hKeyData : PolyTimeComputable keyData := hRead.comp
    ((hClose.comp (hField 0)).append ((hClose.comp hKeyLen).append (hField 2)))
  let maskData (w : Str) := read (close (field 0 w ++ keyLen w) ++ (close (field 1 w) ++ field 2 w))
  have hMaskData : PolyTimeComputable maskData := hRead.comp
    ((hClose.comp ((hField 0).append hKeyLen)).append ((hClose.comp (hField 1)).append (hField 2)))
  refine ⟨fun w => tup [keyData w,maskData w],hKeyData.tup2 hMaskData,?_⟩
  intro sourceBits vertices tape
  let a : Fin 3 → Str := ![unary sourceBits,unary vertices,tape]
  let w := tup (List.ofFn a)
  have hA (j : Fin 3) : field j w = a j := hF j a
  have hKey : keyLen w = unary (4*vertices) := by
    change four (selfDelim (field 1 w)) = _
    rw [show field 1 w = unary vertices from hA 1]
    simpa only [input,List.ofFn_succ,List.ofFn_zero,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      hf (fun _ : Fin 1 => vertices)
  have hCloseEq (i : ℕ) : close (unary i) = encNat i := by simp [close,StringTransducers.rewriteBits,unary,encNat]
  have hJoin (a b : ℕ) : unary a ++ unary b = unary (a+b) := (List.replicate_add a b true).symm
  change tup [keyData w,maskData w] = _
  dsimp only [keyData,maskData]
  rw [show field 0 w = unary sourceBits from hA 0,show field 1 w = unary vertices from hA 1,
    show field 2 w = tape from hA 2,hKey,hJoin,hCloseEq,hCloseEq,hCloseEq,hCloseEq,hr,hr]
  rfl

end QSampVerif.HNTest
