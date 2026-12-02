import Theorems.Lem_QSampVerif_TicketRows

set_option autoImplicit false

namespace QSampVerif.TicketReflectionSerializer

open QAlgorithms.Complexity RealCompilerLayout TicketWordAssembly

private def flagWires (bits step : ℕ) (hstep : step ≤ bits) : Fin 3 ↪ Fin (width bits) where
  toFun i := ⟨![bits + 1 + step, 3 * bits + 8, 3 * bits + 9] i, by
    fin_cases i <;> simp [width] <;> omega⟩
  inj' := by
    intro i j h
    have he := congrArg Fin.val h
    fin_cases i <;> fin_cases j <;> simp at he ⊢ <;> omega

private def startFlag (bits : ℕ) : Fin (width bits) := reflectionFlags bits 0

private def lastFlag (bits : ℕ) : Fin (width bits) := reflectionFlags bits (Fin.last (zeroPattern bits).length)

private def xTemplate : List (RealInstr 3) := RealInstr.xWord 0 1 2
private def zTemplate : List (RealInstr 3) := RealInstr.zWord 0 1 2

private theorem xTemplate_map {n : ℕ} (wire : Fin 3 ↪ Fin n) :
    xTemplate.map (RealInstr.embed wire) = RealInstr.xWord (wire 0) (wire 1) (wire 2) := rfl

private theorem zTemplate_map {n : ℕ} (wire : Fin 3 ↪ Fin n) :
    zTemplate.map (RealInstr.embed wire) = RealInstr.zWord (wire 0) (wire 1) (wire 2) := rfl

private def flagHead (bits : ℕ) : List (RealInstr (width bits)) :=
  RealInstr.xWord (startFlag bits) (zero bits) (spare bits)

private def flagPhase (bits : ℕ) : List (RealInstr (width bits)) :=
  RealInstr.zWord (startFlag bits) (zero bits) (spare bits)

private def lastPhase (bits : ℕ) : List (RealInstr (width bits)) :=
  RealInstr.zWord (lastFlag bits) (zero bits) (spare bits)

private theorem flagWires_aux (bits step : ℕ) (hs : step ≤ bits) :
    flagWires bits step hs 1 = zero bits ∧ flagWires bits step hs 2 = spare bits := by
  constructor <;> apply Fin.ext <;> rfl

private theorem flagWires_zero (bits : ℕ) : flagWires bits 0 (Nat.zero_le bits) 0 = startFlag bits := rfl

private theorem flagWires_last (bits : ℕ) : flagWires bits bits le_rfl 0 = lastFlag bits := by
  apply Fin.ext
  change bits + 1 + bits = bits + 1 + (zeroPattern bits).length
  rw [zeroPattern_length]

private theorem flagTemplate_polytime (isLast : Bool) (word : List (RealInstr 3)) :
    WordComputable (fun bits => word.map (RealInstr.embed
      (flagWires bits (if isLast then bits else 0) (by cases isLast <;> simp)))) := by
  let multiplier : Fin 3 → ℕ := ![if isLast then 2 else 1, 3, 3]
  let shift : Fin 3 → ℕ := ![1, 8, 9]
  obtain ⟨f, hf, hs⟩ := fixedWordFromWires_polytime (fun i => affineField (multiplier i) (shift i))
    (fun i => affineField_polytime _ _) word
  refine ⟨f, hf, fun bits _ => hs (unary bits) _ _ (fun i => ?_)⟩
  rw [affineField_spec]
  congr 1
  fin_cases i <;> cases isLast <;> simp [multiplier, shift, flagWires]
  omega

private theorem flagHead_polytime : WordComputable flagHead := by
  have h := flagTemplate_polytime false xTemplate
  have hSpec : (fun bits => xTemplate.map (RealInstr.embed (flagWires bits 0 (Nat.zero_le bits)))) = flagHead := by
    funext bits
    rw [xTemplate_map, flagWires_zero, (flagWires_aux _ _ _).1, (flagWires_aux _ _ _).2, flagHead]
  exact hSpec ▸ h

private theorem flagPhase_polytime : WordComputable flagPhase := by
  have h := flagTemplate_polytime false zTemplate
  have hSpec : (fun bits => zTemplate.map (RealInstr.embed (flagWires bits 0 (Nat.zero_le bits)))) = flagPhase := by
    funext bits
    rw [zTemplate_map, flagWires_zero, (flagWires_aux _ _ _).1, (flagWires_aux _ _ _).2, flagPhase]
  exact hSpec ▸ h

private theorem lastPhase_polytime : WordComputable lastPhase := by
  have h := flagTemplate_polytime true zTemplate
  have hSpec : (fun bits => zTemplate.map (RealInstr.embed (flagWires bits bits le_rfl))) = lastPhase := by
    funext bits
    rw [zTemplate_map, flagWires_last, (flagWires_aux _ _ _).1, (flagWires_aux _ _ _).2, lastPhase]
  exact hSpec ▸ h

private def rowIndices (bits j : ℕ) : Fin 5 → ℕ := ![j, bits + 1 + j, bits + 2 + j, 3 * bits + 8, 3 * bits + 9]

private def rowWires (bits : ℕ) (j : Fin bits) : Fin 5 ↪ Fin (width bits) where
  toFun k := ⟨rowIndices bits j.val k, by
    have hJ := j.isLt
    fin_cases k <;> simp [rowIndices, width] <;> omega⟩
  inj' := by
    intro x y h
    have he : rowIndices bits j.val x = rowIndices bits j.val y := congrArg Fin.val h
    have hJ := j.isLt
    fin_cases x <;> fin_cases y <;> simp [rowIndices] at he ⊢ <;> omega

private def rowTemplate : List (RealInstr 5) :=
  RealInstr.xWord 0 3 4 ++ RealInstr.ccxWord 1 0 2 ++ RealInstr.xWord 0 3 4

private def reflectionRow (bits : ℕ) (j : Fin bits) : List (RealInstr (width bits)) :=
  rowTemplate.map (RealInstr.embed (rowWires bits j))

private theorem reflectionRow_eq (bits : ℕ) (j : Fin bits) :
    reflectionRow bits j = RealInstr.xWord (tickets bits j) (zero bits) (spare bits) ++
      RealInstr.ccxWord (reflectionFlags bits ⟨j.val, by rw [zeroPattern_length]; exact Nat.lt_succ_of_lt j.isLt⟩)
        (tickets bits j) (reflectionFlags bits ⟨j.val + 1, by rw [zeroPattern_length]; exact Nat.succ_lt_succ j.isLt⟩) ++
      RealInstr.xWord (tickets bits j) (zero bits) (spare bits) := by
  have h₀ : rowWires bits j 0 = tickets bits j := rfl
  have h₁ : rowWires bits j 1 = reflectionFlags bits
      ⟨j.val, by rw [zeroPattern_length]; exact Nat.lt_succ_of_lt j.isLt⟩ := rfl
  have h₂ : rowWires bits j 2 = reflectionFlags bits
      ⟨j.val + 1, by rw [zeroPattern_length]; exact Nat.succ_lt_succ j.isLt⟩ := by
    apply Fin.ext
    change bits + 2 + j.val = bits + 1 + (j.val + 1)
    omega
  have h₃ : rowWires bits j 3 = zero bits := rfl
  have h₄ : rowWires bits j 4 = spare bits := rfl
  have hSpec : reflectionRow bits j = RealInstr.xWord (rowWires bits j 0) (rowWires bits j 3) (rowWires bits j 4) ++
    RealInstr.ccxWord (rowWires bits j 1) (rowWires bits j 0) (rowWires bits j 2) ++
    RealInstr.xWord (rowWires bits j 0) (rowWires bits j 3) (rowWires bits j 4) := rfl
  rw [hSpec, h₀, h₁, h₂, h₃, h₄]

private theorem reflectionRows_eq (bits : ℕ) :
    RealInstr.basisReflectionRows (zeroPattern bits) (reflectionFlags bits) (zero bits) (spare bits) =
      (List.finRange bits).map (reflectionRow bits) := by
  apply List.ext_getElem
  · simp [RealInstr.basisReflectionRows]
  · intro j hj hj'
    have hIdx : j < bits := by simpa using hj'
    have hPat : j < (zeroPattern bits).length := by simpa
    have hPair : (zeroPattern bits)[j] = (tickets bits ⟨j, hIdx⟩, false) := by
      simp [zeroPattern, List.getElem_map, List.getElem_finRange]
    simp only [RealInstr.basisReflectionRows, List.getElem_ofFn, List.getElem_map, List.getElem_finRange]
    rw [show (zeroPattern bits).get ⟨j, hPat⟩ = (tickets bits ⟨j, hIdx⟩, false) from hPair]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [reflectionRow_eq]
    rfl

private def scale (n : ℕ) := StringTransducers.rewriteBits [] [] (fun _ => unary n)

private theorem scale_spec (n k : ℕ) : scale n (unary k) = unary (n * k) := by
  have hCopies : ∀ w : Str, w.flatMap (fun _ => unary n) = unary (n * w.length) := by
    intro w
    induction w with
    | nil => simp [unary]
    | cons b w ih =>
      simp only [List.flatMap_cons, List.length_cons, ih, Nat.mul_succ]
      rw [Nat.add_comm (n * w.length)]
      exact (List.replicate_add n (n * w.length) true).symm
  unfold scale StringTransducers.rewriteBits
  rw [List.nil_append, List.append_nil, hCopies]
  simp [unary]

private theorem rowField_polytime :
    ∃ f : ℕ → ℕ → ℕ → Str → Str,
      (∀ a d c : ℕ, PolyTimeComputable (f a d c)) ∧
      ∀ a d c w j : ℕ, f a d c (TicketRows.rowInput w j) = encNat (a * w + d * j + c) := by
  obtain ⟨width, hWidth, hw⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨index, hIndex, hi⟩ := TupleFieldEmitter.extractField_polytime 1
  let f (a d c : ℕ) := affineField 1 c ∘ (fun w => scale a (width w) ++ scale d (index w))
  have hScale (k : ℕ) : PolyTimeComputable (scale k) := StringTransducers.rewriteBits_polytime ..
  refine ⟨f, fun a d c => (affineField_polytime 1 c).comp (((hScale a).comp hWidth).append ((hScale d).comp hIndex)),
    fun a d c w j => ?_⟩
  have hWidthSpec : width (TicketRows.rowInput w j) = unary w := by
    exact hw [] rfl _ _
  have hIndexSpec : index (TicketRows.rowInput w j) = unary j := by
    have hCode : TicketRows.rowInput w j = tup [unary w] ++ selfDelim (unary j) ++ [] := by
      simp [TicketRows.rowInput, tup]
    rw [hCode, hi [unary w] rfl]
  change affineField 1 c (scale a (width (TicketRows.rowInput w j)) ++ scale d (index (TicketRows.rowInput w j))) = _
  rw [hWidthSpec, hIndexSpec, scale_spec, scale_spec]
  rw [show unary (a * w) ++ unary (d * j) = unary (a * w + d * j) from (List.replicate_add ..).symm,
    affineField_spec, Nat.one_mul]

private theorem reflectionRow_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (bits : ℕ) (j : Fin bits), f (TicketRows.rowInput bits j.val) = PhysicalEmitter.encodeWord (reflectionRow bits j) := by
  obtain ⟨field, hField, hs⟩ := rowField_polytime
  let a : Fin 5 → ℕ := ![0, 1, 1, 3, 3]
  let d : Fin 5 → ℕ := ![1, 1, 1, 0, 0]
  let c : Fin 5 → ℕ := ![0, 1, 2, 8, 9]
  obtain ⟨f, hf, hfSpec⟩ := fixedWordFromWires_polytime (fun k => field (a k) (d k) (c k)) (fun _ => hField ..) rowTemplate
  refine ⟨f, hf, fun bits j => hfSpec _ _ (rowWires bits j) (fun k => ?_)⟩
  rw [hs]
  congr 1
  fin_cases k <;> simp [a, d, c, rowWires, rowIndices] <;> omega

private theorem reflectionRows_polytime : WordComputable (fun bits => ((List.finRange bits).map (reflectionRow bits)).flatten) := by
  obtain ⟨row, hRow, hs⟩ := reflectionRow_polytime
  obtain ⟨rows, hRows, ht⟩ := TicketRows.rowInputs_polytime
  obtain ⟨map, hMap, hm⟩ := StackMachineComposition.TupleMap.map_polytime hRow
  refine ⟨map ∘ rows, hMap.comp hRows, fun bits _ => ?_⟩
  change map (rows (unary bits)) = _
  rw [ht, hm, TicketRows.rowInputs, ← TicketRows.finRange_values]
  simp only [PhysicalEmitter.encodeWord, List.flatMap, List.map_flatten, List.map_map]
  have hRowCode : row ∘ TicketRows.rowInput bits ∘ Fin.val =
      fun j : Fin bits => (List.map PhysicalEmitter.encodeGate (reflectionRow bits j)).flatten := funext (hs bits)
  rw [hRowCode, List.flatten_flatten, List.map_map]
  rfl

/-- Serialize the exact zero-ticket reflection on the dynamically sized workspace. -/
theorem reflectionCode_polytime : WordComputable reflectionWord := by
  let forward (bits : ℕ) := flagHead bits ++ ((List.finRange bits).map (reflectionRow bits)).flatten
  have hForward : WordComputable forward := WordComputable.append flagHead_polytime reflectionRows_polytime
  have he : reflectionWord = fun bits => forward bits ++ lastPhase bits ++ (forward bits).reverse := by
    funext bits
    rw [reflectionWord, RealInstr.basisReflectionWord_eq_rows, reflectionRows_eq]
    rfl
  rw [he]
  exact WordComputable.append (WordComputable.append hForward lastPhase_polytime) (WordComputable.reverse hForward)

/-- Serialize the exact empty-pattern reflection supplying the amplifier's global sign. -/
theorem minusCode_polytime : WordComputable minusWord := by
  have he : minusWord = fun bits => flagHead bits ++ flagPhase bits ++ (flagHead bits).reverse := by
    funext bits
    rfl
  rw [he]
  exact WordComputable.append (WordComputable.append flagHead_polytime flagPhase_polytime)
    (WordComputable.reverse flagHead_polytime)

/-- A single unary-input classical machine emits the complete amplified T approximation
at every precision used by the target circuit compiler. -/
theorem effectiveAmplifiedCode_polytime : WordComputable amplifiedTWord :=
  amplifiedCode_polytime TicketRows.prepareCode_polytime effectiveSelectCode_polytime reflectionCode_polytime minusCode_polytime

end QSampVerif.TicketReflectionSerializer
