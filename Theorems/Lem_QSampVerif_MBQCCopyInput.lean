import Theorems.Lem_QSampVerif_MBQCCopyReplay
import Theorems.Lem_QSampVerif_BrickworkReportAddress
import Theorems.Lem_QSampVerif_RSPTapeField

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic MBQCPadWord

/-- Addresses of one copy in the original ordered source and MBQC stages.
The vertices and mask coins are stored in column-major order. -/
structure MBQCCopyLayout where
  rows : ℕ
  columns : ℕ
  firstVertex : ℕ
  firstMask : ℕ
  firstRound : ℕ

namespace MBQCCopyLayout

def vertexIndex (rows row col offset : ℕ) : ℕ := offset + col*rows + row

theorem vertexIndex_lt {rows columns row col offset : ℕ} (hr : row < rows) (hc : col < columns) :
    vertexIndex rows row col offset < offset + columns*rows := by
  have hCol := Nat.mul_le_mul_right rows (Nat.succ_le_of_lt hc)
  rw [Nat.succ_mul] at hCol
  unfold vertexIndex
  omega

theorem vertexIndex_program : HasProgram (fun a : Fin 4 → ℕ => vertexIndex (a 0) (a 1) (a 2) (a 3)) :=
  add (add (argument 3) (mul (argument 2) (argument 0))) (argument 1)

/-- Look up a vertex's field in a table ordered by copy, column and row. -/
theorem vertexFieldAt_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (table : List Str) (rows row col offset : ℕ) (h : vertexIndex rows row col offset < table.length),
      f (tup [input (![rows,row,col,offset] : Fin 4 → ℕ),tup table]) = table[vertexIndex rows row col offset] := by
  obtain ⟨index,hIndex,hi⟩ := vertexIndex_program
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  refine ⟨fun w => lookup (tup [index (field 0 w),field 1 w]),hLookup.comp ((hIndex.comp (hField 0)).tup2 (hField 1)),?_⟩
  intro table rows row col offset hFit
  let a : Fin 4 → ℕ := ![rows,row,col,offset]
  let fields : Fin 2 → Str := ![input a,tup table]
  let w := tup (List.ofFn fields)
  have h₀ : field 0 w = input a := hF 0 fields
  have h₁ : field 1 w = tup table := hF 1 fields
  change lookup (tup [index (field 0 w),field 1 w]) = _
  rw [h₀,h₁,hi]
  exact hl table _ hFit

/-- Access a four-bit initial X/T key in the previously generated source
key table, in the public order of the MBQC graph vertices. -/
theorem initialKeyAt_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (keys : List Key) (rows row col offset : ℕ) (h : vertexIndex rows row col offset < keys.length),
      f (tup [input (![rows,row,col,offset] : Fin 4 → ℕ),tup (keys.map word)]) =
        word keys[vertexIndex rows row col offset] := by
  obtain ⟨f,hf,h⟩ := vertexFieldAt_polytime
  refine ⟨f,hf,fun keys rows row col offset i => ?_⟩
  rw [h _ _ _ _ _ (by simpa only [List.length_map] using i),List.getElem_map]

/-- Read the independent horizontal mask coin at the copy's vertex address. -/
theorem maskAt_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (tape : Str) (rows row col offset : ℕ),
      f (tup [input (![rows,row,col,offset] : Fin 4 → ℕ),tape]) =
        [tape.getD (vertexIndex rows row col offset) false] := by
  obtain ⟨index,hIndex,hi⟩ := vertexIndex_program
  obtain ⟨read,hRead,hr⟩ := RSPTapeField.read_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let frame := TicketWordAssembly.affineField 1 0
  let width := StringTransducers.rewriteBits (encNat 1) [] (fun b => [b])
  have hFrame : PolyTimeComputable frame := TicketWordAssembly.affineField_polytime ..
  have hWidth : PolyTimeComputable width := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => read (frame (index (field 0 w)) ++ width (field 1 w)),
    hRead.comp ((hFrame.comp (hIndex.comp (hField 0))).append (hWidth.comp (hField 1))),?_⟩
  intro tape rows row col offset
  let a : Fin 4 → ℕ := ![rows,row,col,offset]
  let fields : Fin 2 → Str := ![input a,tape]
  let w := tup (List.ofFn fields)
  have h₀ : field 0 w = input a := hF 0 fields
  have h₁ : field 1 w = tape := hF 1 fields
  change read (frame (index (field 0 w)) ++ width (field 1 w)) = _
  rw [h₀,h₁,hi]
  let i := vertexIndex rows row col offset
  change read (TicketWordAssembly.affineField 1 0 (unary i) ++ width tape) = _
  have ht : width tape = encNat 1 ++ tape := by simp [width,StringTransducers.rewriteBits]
  rw [TicketWordAssembly.affineField_spec,Nat.one_mul,Nat.add_zero,ht,hr]
  rfl

/-- Instantiate the local replay with the original bounded verifier view.
Its initial keys come from the retained source rows. -/
def replay (layout : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key)
    (maskTape : Str) (V : ClassicalVerifier) (x : Str) (tr : List (Str × Str)) : MBQCCopyReplay where
  rows := layout.rows
  choice := choice
  initial := fun row col => keys.getD (vertexIndex layout.rows row col layout.firstVertex) (0,0)
  mask := fun row col => maskTape.getD (vertexIndex layout.rows row col layout.firstMask) false
  report := fun row col =>
    let recorded := tr.getD (layout.firstRound + brickworkHorizontalRound layout.rows row col) ([],[])
    (recorded.2.take (V.msgBound x)).getD 0 false

end MBQCCopyLayout

end QSampVerif
