import Theorems.Lem_QSampVerif_NativeProgramInterpreter
import Theorems.Lem_QSampVerif_NativeLiteralSerialization

set_option autoImplicit false

namespace QSampVerif.NativeProgramInterpreter

open NativeLiteralSerialization UnaryTupleArithmetic QAlgorithms.Complexity

variable {n slots bits : ℕ}

private theorem layoutPattern_length (r : Row n slots bits) : (layout r).pattern.length = bits := by
  change (List.ofFn (fun j : Fin bits => (recordWire n slots bits r.slot j, r.code j))).length = bits
  exact List.length_ofFn

theorem expandedPattern_length (r : Row n slots bits) :
    (expandedPattern (layout r)).length = bits + 1 := by
  simp [expandedPattern, layoutPattern_length]

/-- The last literal is the selection flag. All earlier literals read their
corresponding immutable slot wire. -/
theorem literalAddress (r : Row n slots bits) (j : Fin (expandedPattern (layout r)).length) :
    ((expandedPattern (layout r)).get j).1.val =
      if j.val < bits then n + r.slot.val * bits + j.val else n + slots * bits := by
  have hLen := layoutPattern_length r
  rw [List.get_eq_getElem]
  have hj : j.val < ((layout r).pattern ++ [((layout r).target, true)]).length := j.isLt
  change (((layout r).pattern ++ [((layout r).target, true)])[j.val]'hj).1.val = _
  by_cases h : j.val < bits
  · have h' : j.val < (layout r).pattern.length := by simpa only [hLen]
    rw [if_pos h, List.getElem_append_left h']
    change ((List.ofFn (fun j : Fin bits => (recordWire n slots bits r.slot j, r.code j)))[j.val]'(by
      rw [List.length_ofFn]
      exact h)).1.val = _
    rw [List.getElem_ofFn]
    rfl
  · have h' : (layout r).pattern.length ≤ j.val := by simpa only [hLen] using Nat.le_of_not_gt h
    rw [if_neg h, List.getElem_append_right h']
    simp only [List.getElem_singleton]
    rfl

theorem literalValue (r : Row n slots bits) (j : Fin (expandedPattern (layout r)).length) :
    ((expandedPattern (layout r)).get j).2 =
      if h : j.val < bits then r.code ⟨j.val, h⟩ else true := by
  have hLen := layoutPattern_length r
  rw [List.get_eq_getElem]
  have hj : j.val < ((layout r).pattern ++ [((layout r).target, true)]).length := j.isLt
  change (((layout r).pattern ++ [((layout r).target, true)])[j.val]'hj).2 = _
  by_cases h : j.val < bits
  · have h' : j.val < (layout r).pattern.length := by simpa only [hLen]
    rw [dif_pos h, List.getElem_append_left h']
    change ((List.ofFn (fun j : Fin bits => (recordWire n slots bits r.slot j, r.code j)))[j.val]'(by
      rw [List.length_ofFn]
      exact h)).2 = _
    rw [List.getElem_ofFn]
  · have h' : (layout r).pattern.length ≤ j.val := by simpa only [hLen] using Nat.le_of_not_gt h
    rw [dif_neg h, List.getElem_append_right h']
    simp only [List.getElem_singleton]

theorem targetAddress (r : Row n slots bits) (j : Fin 1) :
    (targetWire (layout r) j).val = n + slots * bits := rfl

theorem flagAddresses (r : Row n slots bits) (j : Fin ((expandedPattern (layout r)).length + 1))
    (i : Fin 3) :
    (flagWires (layout r) j i).val =
      ![n + slots * bits + 1 + j.val, n + slots * bits + bits + 3, n + slots * bits + bits + 4] i := by
  fin_cases i <;> rfl

theorem rowAddresses (r : Row n slots bits) (j : Fin (expandedPattern (layout r)).length) (i : Fin 5) :
    (rowWires (layout r) j i).val =
      ![n + slots * bits + 1 + j.val,
        if j.val < bits then n + r.slot.val * bits + j.val else n + slots * bits,
        n + slots * bits + 1 + (j.val + 1), n + slots * bits + bits + 3, n + slots * bits + bits + 4] i := by
  fin_cases i
  · rfl
  · exact literalAddress r j
  · rfl
  · rfl
  · rfl

/-- The interpreter's variable-width literal match has a uniform serializer
whenever the slot metadata and individual opcode bits are given by unary programs. -/
theorem literalCircuit_polytime {D : Type} {k : ℕ} (args : D → Fin k → ℕ)
    (data slots bits slot : (Fin k → ℕ) → ℕ)
    (hData : HasProgram data) (hSlots : HasProgram slots) (hBits : HasProgram bits) (hSlot : HasProgram slot)
    (row : ∀ d, Row (data (args d)) (slots (args d)) (bits (args d)))
    (hRowSlot : ∀ d, (row d).slot.val = slot (args d))
    (sign : (Fin (k + 1) → ℕ) → ℕ) (hSign : HasProgram sign)
    (hSignSpec : ∀ d (i : Fin (bits (args d))),
      sign (Fin.snoc (args d) i.val) = if (row d).code i then 1 else 0) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d,
      f (input (args d)) = encCirc (NativeLiteralMatch.circuit (layout (row d))) := by
  let L (d : D) := layout (row d)
  let p (a : Fin k → ℕ) := data a + slots a * bits a
  have hp : HasProgram p := add hData (mul hSlots hBits)
  have ha : WirePrograms args (fun d => targetWire (L d)) :=
    ⟨fun _ => p, fun _ => hp, fun _ _ => rfl⟩
  have flag (j : ∀ d, Fin ((expandedPattern (L d)).length + 1))
      (pos : (Fin k → ℕ) → ℕ) (hPos : HasProgram pos) (hj : ∀ d, (j d).val = pos (args d)) :
      WirePrograms args (fun d => flagWires (L d) (j d)) := by
    let field (i : Fin 3) (a : Fin k → ℕ) :=
      ![p a + 1 + pos a, p a + bits a + 3, p a + bits a + 4] i
    refine ⟨field, ?_, fun d i => ?_⟩
    · intro i
      fin_cases i
      · exact add (add hp (constant 1)) hPos
      · exact add (add hp hBits) (constant 3)
      · exact add (add hp hBits) (constant 4)
    · rw [flagAddresses, hj]
  have hHead := flag (fun _ => 0) (fun _ => 0) (constant 0) (fun _ => rfl)
  have hPhase := flag (fun d => Fin.last (expandedPattern (L d)).length)
    (fun a => bits a + 1) (add hBits (constant 1)) (fun d => expandedPattern_length (row d))
  let prev (a : Fin (k + 1) → ℕ) (i : Fin k) := a i.castSucc
  let idx (a : Fin (k + 1) → ℕ) := a (Fin.last k)
  have hLift {f : (Fin k → ℕ) → ℕ} (hf : HasProgram f) : HasProgram (f ∘ prev) :=
    reindex hf (fun i a => a i.castSucc) (fun i => argument i.castSucc)
  have hi : HasProgram idx := argument (Fin.last k)
  let address (a : Fin (k + 1) → ℕ) := if idx a < bits (prev a) then
    data (prev a) + slot (prev a) * bits (prev a) + idx a else p (prev a)
  have hAddress : HasProgram address :=
    ifLt hi (hLift hBits) (add (add (hLift hData) (mul (hLift hSlot) (hLift hBits))) hi) (hLift hp)
  let rowValue (j : Fin 5) (a : Fin (k + 1) → ℕ) :=
    ![p (prev a) + 1 + idx a, address a,
      p (prev a) + 1 + (idx a + 1), p (prev a) + bits (prev a) + 3,
      p (prev a) + bits (prev a) + 4] j
  let Rows := Σ d, Fin (expandedPattern (L d)).length
  let rowArgs (r : Rows) : Fin (k + 1) → ℕ := Fin.snoc (args r.1) r.2.val
  have hPrev (r : Rows) : prev (rowArgs r) = args r.1 := by
    funext j
    exact Fin.snoc_castSucc _ _ _
  have hIdx (r : Rows) : idx (rowArgs r) = r.2.val := Fin.snoc_last _ _
  have hRows : WirePrograms rowArgs (fun r => rowWires (L r.1) r.2) := by
    refine ⟨rowValue, ?_, ?_⟩
    · intro j
      fin_cases j
      · exact add (add (hLift hp) (constant 1)) hi
      · exact hAddress
      · exact add (add (hLift hp) (constant 1)) (add hi (constant 1))
      · exact add (add (hLift hp) (hLift hBits)) (constant 3)
      · exact add (add (hLift hp) (hLift hBits)) (constant 4)
    · intro r j
      rw [rowAddresses]
      simp only [rowValue, address, hPrev, hIdx, p, hRowSlot]
  let index (a : Fin (k + 1) → ℕ) := if idx a < bits (prev a) then sign a else 1
  have hIndex : HasProgram index := ifLt hi (hLift hBits) hSign (constant 1)
  have hIndexSpec (r : Rows) :
      index (rowArgs r) = if ((expandedPattern (L r.1)).get r.2).2 then 1 else 0 := by
    rw [literalValue]
    simp only [index, hPrev, hIdx]
    by_cases h : r.2.val < bits (args r.1)
    · rw [if_pos h, dif_pos h]
      exact hSignSpec r.1 ⟨_, h⟩
    · rw [if_neg h, dif_neg h]
      rfl
  exact NativeLiteralSerialization.circuit_polytime args L (fun a => bits a + 1) (add hBits (constant 1))
    (fun d => (expandedPattern_length (row d)).symm) ha hHead hPhase hRows index hIndex hIndexSpec

end QSampVerif.NativeProgramInterpreter
