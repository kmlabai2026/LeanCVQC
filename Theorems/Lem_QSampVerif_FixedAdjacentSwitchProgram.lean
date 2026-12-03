import Theorems.Lem_QSampVerif_FixedAdjacentPositionProgram
import Theorems.Lem_QSampVerif_RSPTapeField

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

def neighboringSwitchCode (s : ℕ × Bool) : Str := tup [unary s.1,[s.2]]

/-- Match each computed enable bit with its original public switch
address in chronological order. -/
theorem fixedAdjacentSwitchRecords_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (n : ℕ) (mask : Str),
      mask.length = (fixedAdjacentPositions n).length →
      f (tup [unary n,mask]) = tup (((fixedAdjacentPositions n).zip mask).map neighboringSwitchCode) := by
  obtain ⟨positions,hPositions,hp⟩ := fixedAdjacentPositions_polytime
  obtain ⟨read,hRead,hr⟩ := RSPTapeField.read_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let addr := field 1
  let bank := positions ∘ field 0 ∘ field 0
  let mask := field 1 ∘ field 0
  have hBank : PolyTimeComputable bank := hPositions.comp ((hField 0).comp (hField 0))
  have hMask : PolyTimeComputable mask := (hField 1).comp (hField 0)
  let close := StringTransducers.rewriteBits [] (false :: encNat 1) (fun b => [b])
  have hClose : PolyTimeComputable close := StringTransducers.rewriteBits_polytime ..
  let position (w : Str) := lookup (tup [addr w,bank w])
  have hPosition : PolyTimeComputable position := hLookup.comp ((hField 1).tup2 hBank)
  let enabled (w : Str) := read (close (addr w) ++ mask w)
  have hEnabled : PolyTimeComputable enabled := hRead.comp ((hClose.comp (hField 1)).append hMask)
  let emit (w : Str) := selfDelim (tup [position w,enabled w])
  have hEmit : PolyTimeComputable emit := StringTransducers.selfDelim_polytime.comp (hPosition.tup2 hEnabled)
  obtain ⟨loop,hLoop,hs⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  let ident := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdent : PolyTimeComputable ident := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [ident w,unary (field 1 w).length]),
    hLoop.comp (hIdent.tup2 (unaryLength_polytime.comp (hField 1))),?_⟩
  intro n bits hSize
  let input := tup [unary n,bits]
  let switches := (fixedAdjacentPositions n).zip bits
  have hLen : switches.length = bits.length := by simp [switches,hSize]
  have hOne (i : ℕ) (hi : i < bits.length) : emit (tup [input,unary i]) =
      selfDelim (neighboringSwitchCode (switches[i]'(by omega))) := by
    let w := tup [input,unary i]
    have h0 : field 0 w = input := hF 0 ![input,unary i]
    have h1 : field 1 w = unary i := hF 1 ![input,unary i]
    have hMaskEq : mask w = bits := by
      change field 1 (field 0 w) = _
      rw [h0]
      exact hF 1 ![unary n,bits]
    have hBankEq : bank w = tup ((fixedAdjacentPositions n).map unary) := by
      change positions (field 0 (field 0 w)) = _
      rw [h0,show field 0 input = unary n from hF 0 ![unary n,bits],hp]
    have hPos : position w = unary ((fixedAdjacentPositions n)[i]'(by omega)) := by
      change lookup (tup [field 1 w,bank w]) = _
      rw [h1,hBankEq,hl _ _ (by simpa only [List.length_map,← hSize] using hi),List.getElem_map]
    have hZip : switches[i]'(by omega) =
        ((fixedAdjacentPositions n)[i]'(by omega),bits[i]) := by
      simp only [switches,List.getElem_zip]
    have hBit : enabled w = [bits[i]] := by
      change read (close (field 1 w) ++ mask w) = _
      rw [h1,hMaskEq,show close (unary i) = encNat i ++ encNat 1 by
        simp [close,StringTransducers.rewriteBits,encNat,unary,List.append_assoc],List.append_assoc,hr]
      simp only [List.ofFn_succ,List.ofFn_zero,Fin.val_zero,Nat.add_zero]
      rw [List.getD_eq_getElem _ _ hi]
    change selfDelim (tup [position w,enabled w]) = _
    rw [hPos,hBit,hZip]
    rfl
  change loop (tup [ident input,unary (field 1 input).length]) = _
  rw [show ident input = input by simp [ident,StringTransducers.rewriteBits],
    show field 1 input = bits from hF 1 ![unary n,bits],hs]
  have hList : (List.range bits.length).map (fun i => emit (tup [input,unary i])) =
      switches.map (selfDelim ∘ neighboringSwitchCode) := by
    apply List.ext_getElem
    · simp [hLen]
    · intro j hj hk
      rw [List.getElem_map,List.getElem_range,List.getElem_map]
      exact hOne j (by simpa using hj)
  change ((List.range bits.length).map (fun i => emit (tup [input,unary i]))).flatten = _
  rw [hList]
  simp only [tup,List.flatMap,List.map_map,Function.comp_def]
  rfl

/-- The fair tape determines the private enable flags of the fixed
schedule, with all addresses remaining public. -/
theorem fixedAdjacentSwitchRecordsFromTape_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (n width : ℕ) (bits : Qubits (n*width)),
      let π := priorityOrder (priorityTapeEquiv n width bits)
      f (tup [tup [List.ofFn bits,unary 0,unary width],unary n]) =
        tup ((fixedAdjacentSwitches (List.ofFn π)).map neighboringSwitchCode) := by
  obtain ⟨flags,hFlags,hf⟩ := fixedAdjacentSwitchMaskFromTape_polytime
  obtain ⟨render,hRender,hr⟩ := fixedAdjacentSwitchRecords_polytime
  obtain ⟨size,hSize,hs⟩ := tupField_polytime (1 : Fin 2)
  refine ⟨fun w => render (tup [size w,flags w]),hRender.comp (hSize.tup2 hFlags),?_⟩
  intro n width bits π
  let header := tup [List.ofFn bits,unary 0,unary width]
  let w := tup [header,unary n]
  let ss := fixedAdjacentSwitches (List.ofFn π)
  have hPos : ss.map Prod.fst = fixedAdjacentPositions n := by
    simpa only [ss,List.length_ofFn] using fixedAdjacentSwitches_positions (List.ofFn π)
  have hLen : (ss.map Prod.snd).length = (fixedAdjacentPositions n).length := by
    rw [← hPos]
    simp
  change render (tup [size w,flags w]) = _
  rw [show size w = unary n from hs ![header,unary n],show flags w = ss.map Prod.snd from hf n width bits,hr _ _ hLen]
  rw [← hPos]
  have hZip : (ss.map Prod.fst).zip (ss.map Prod.snd) = ss := by
    induction ss with
    | nil => rfl
    | cons j jobs ih => cases j; simp [ih]
  rw [hZip]

end QSampVerif
