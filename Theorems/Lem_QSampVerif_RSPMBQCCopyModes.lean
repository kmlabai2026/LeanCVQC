import Theorems.Lem_QSampVerif_MBQCCopyReplay
import Theorems.Lem_QSampVerif_RSPSetupCompiler
import Theorems.Lem_QSampVerif_NativeTemplateStream

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms.Complexity HonestSourceEval

/-- Brickwork dimensions are public. The optional color belongs to the
verifier's private setup and is absent on a real copy. -/
structure RSPCopyShape where
  rows : ℕ
  columns : ℕ
  trapColor : Option Bool

namespace RSPCopyShape

def colorBits : Option Bool → Str
  | none => [false,false]
  | some c => [true,c]

def inputMode (color : Option Bool) (row column : ℕ) : RSPComputationMode :=
  match color with
  | none => .equatorial
  | some c => if decide ((row+column)%2 = 1) == c then .equatorial else .computational

def modes (shape : RSPCopyShape) : List RSPComputationMode :=
  (List.range shape.columns).flatMap fun column =>
    (List.range shape.rows).map fun row => inputMode shape.trapColor row column

def encode (shape : RSPCopyShape) : Str :=
  tup [tup [colorBits shape.trapColor,unary shape.rows],unary shape.columns]

theorem inputMode_trap {rows columns : ℕ} (color : Bool) (row : Fin rows) (column : Fin columns) :
    inputMode (some color) row.val column.val =
      if TrapCopy.brickColor (row,column) == color then .equatorial else .computational := rfl

@[simp] theorem modes_length (shape : RSPCopyShape) : shape.modes.length = shape.rows * shape.columns := by
  unfold modes
  suffices ∀ columns : List ℕ,
      (columns.flatMap fun column => (List.range shape.rows).map fun row =>
        inputMode shape.trapColor row column).length = shape.rows * columns.length by
    rw [this,List.length_range]
  intro columns
  induction columns with
  | nil => simp
  | cons column columns ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,List.length_cons,Nat.mul_succ]
    exact Nat.add_comm _ _

private def parity (w : Str) : Str := [w.foldl (fun p _ => !p) false]

private theorem parity_spec (w : Str) : parity w = [decide (w.length % 2 = 1)] := by
  have h (p : Bool) : w.foldl (fun q _ => !q) p = (p ^^ decide (w.length % 2 = 1)) := by
    induction w generalizing p with
    | nil => cases p <;> rfl
    | cons _ w ih =>
      rw [List.foldl_cons,ih]
      have hOdd : decide ((w.length+1)%2 = 1) = !decide (w.length%2 = 1) := by
        by_cases hn : w.length%2 = 1
        · have hn' : ¬ (w.length+1)%2 = 1 := by omega
          simp [hn,hn']
        · have hn' : (w.length+1)%2 = 1 := by omega
          simp [hn,hn']
      rw [List.length_cons,hOdd]
      cases p <;> cases (decide (w.length % 2 = 1)) <;> rfl
  simp [parity,h]

private theorem localMode_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (color : Option Bool) (p : Bool), f (colorBits color ++ [p]) =
      [match color with | none => true | some c => p == c] := by
  let mode (w : Str) := [!(w.getD 0 false) || (w.getD 1 false == w.getD 2 false)]
  obtain ⟨f,hf,h⟩ := FiniteStateReadout.bounded_polytime 3 mode
  refine ⟨f,hf,fun color p => ?_⟩
  cases color with
  | none => rw [h _ (by rfl)]; rfl
  | some c =>
    rw [h _ (by rfl)]
    cases c <;> cases p <;> rfl

/-- A nested pair of indexed streams generates the private source mode for
every vertex of a copy in the same column-major order used by the prover. -/
theorem modes_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ shape : RSPCopyShape, f shape.encode = rspModeWord shape.modes := by
  obtain ⟨mode,hMode,hm⟩ := localMode_polytime
  choose field hField hf using (fun j : Fin 2 => tupField_polytime j)
  have hParity : PolyTimeComputable parity :=
    FiniteStateReadout.polytime (fun (p : Bool) _ => !p) (fun p => [p]) false
  let color := field 0 ∘ field 0
  let column := field 1 ∘ field 0
  let bit := parity ∘ (fun w => field 1 w ++ column w)
  have hBit : PolyTimeComputable bit := hParity.comp ((hField 1).append ((hField 1).comp (hField 0)))
  let vertex := mode ∘ (fun w => color w ++ bit w)
  obtain ⟨rows,hRows,hr⟩ := NativeTemplateStream.indexedRows_polytime
    (hMode.comp (((hField 0).comp (hField 0)).append hBit))
  let columnInput (w : Str) := tup [tup [color w,field 1 w],column w]
  have hColumn : PolyTimeComputable columnInput :=
    (((hField 0).comp (hField 0)).tup2 (hField 1)).tup2 ((hField 1).comp (hField 0))
  obtain ⟨f,hf',hStream⟩ := NativeTemplateStream.indexedRows_polytime (hRows.comp hColumn)
  refine ⟨f,hf',fun shape => ?_⟩
  unfold encode
  rw [hStream]
  have hVertex (columnNum rowNum : ℕ) :
      vertex (tup [tup [colorBits shape.trapColor,unary columnNum],unary rowNum]) =
        [(inputMode shape.trapColor rowNum columnNum).codeBit] := by
    let inner := tup [colorBits shape.trapColor,unary columnNum]
    let fields : Fin 2 → Str := ![inner,unary rowNum]
    let w := tup (List.ofFn fields)
    have h₀ : field 0 w = inner := hf 0 fields
    have h₁ : field 1 w = unary rowNum := hf 1 fields
    have hColor : color w = colorBits shape.trapColor := by
      change field 0 (field 0 w) = _
      rw [h₀]
      exact hf 0 ![colorBits shape.trapColor,unary columnNum]
    have hColumnEq : column w = unary columnNum := by
      change field 1 (field 0 w) = _
      rw [h₀]
      exact hf 1 ![colorBits shape.trapColor,unary columnNum]
    change mode (color w ++ parity (field 1 w ++ column w)) = _
    rw [hColor,h₁,hColumnEq,parity_spec]
    simp only [List.length_append,unary,List.length_replicate]
    rw [hm]
    cases h : shape.trapColor with
    | none => rfl
    | some c =>
      change [decide ((rowNum + columnNum) % 2 = 1) == c] = _
      simp only [inputMode]
      split <;> simp_all [RSPComputationMode.codeBit]
  have hColumnWord (j : ℕ) :
      rows (columnInput (tup [tup [colorBits shape.trapColor,unary shape.rows],unary j])) =
        (List.range shape.rows).map (fun i => (inputMode shape.trapColor i j).codeBit) := by
    let inner := tup [colorBits shape.trapColor,unary shape.rows]
    let fields : Fin 2 → Str := ![inner,unary j]
    let w := tup (List.ofFn fields)
    have h₀ : field 0 w = inner := hf 0 fields
    have h₁ : field 1 w = unary j := hf 1 fields
    have hColor : color w = colorBits shape.trapColor := by
      change field 0 (field 0 w) = _
      rw [h₀]
      exact hf 0 ![colorBits shape.trapColor,unary shape.rows]
    have hColumnEq : column w = unary shape.rows := by
      change field 1 (field 0 w) = _
      rw [h₀]
      exact hf 1 ![colorBits shape.trapColor,unary shape.rows]
    change rows (tup [tup [color w,field 1 w],column w]) = _
    rw [hColor,h₁,hColumnEq,hr]
    change (List.range shape.rows).flatMap (fun i =>
      vertex (tup [tup [colorBits shape.trapColor,unary j],unary i])) = _
    simp only [hVertex]
    induction List.range shape.rows with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  change ((List.range shape.columns).flatMap fun j =>
    rows (columnInput (tup [tup [colorBits shape.trapColor,unary shape.rows],unary j]))) = _
  simp only [hColumnWord,rspModeWord,modes,List.map_flatMap,List.map_map,Function.comp_def]

end RSPCopyShape

/-- Prepare vertices of all copies in their fixed order. Vertices of each
copy are consecutive, with the position fixed by its row and column. -/
def rspCopyModes (copies : List RSPCopyShape) : List RSPComputationMode := copies.flatMap RSPCopyShape.modes

theorem rspCopyModes_length (copies : List RSPCopyShape) :
    (rspCopyModes copies).length = (copies.map fun shape => shape.rows*shape.columns).sum := by
  induction copies with
  | nil => rfl
  | cons shape shapes ih => simp [rspCopyModes] at ih ⊢

theorem rspCopyModes_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ copies : List RSPCopyShape, f (tup (copies.map RSPCopyShape.encode)) = rspModeWord (rspCopyModes copies) := by
  obtain ⟨mode,hMode,hm⟩ := RSPCopyShape.modes_polytime
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime hMode
  refine ⟨f,hf,fun copies => ?_⟩
  rw [h,List.flatMap_map]
  simp only [rspModeWord,rspCopyModes,List.map_flatMap]
  exact List.flatMap_congr (fun shape _ => hm shape)

/-- Compile the literal Section 14 source setup from the ordered copies,
including the computational padding cells after all used MBQC vertices. -/
theorem rspSetupFromCopies_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (C₀ d κ depth bits cap : ℕ) (copies : List RSPCopyShape) (code : Str),
      f (tup [unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,
        tup (copies.map RSPCopyShape.encode),code]) =
        (rspSetupFromModes C₀ d κ depth bits cap (rspCopyModes copies) code).encode := by
  obtain ⟨mode,hMode,hm⟩ := rspCopyModes_polytime
  obtain ⟨setup,hSetup,hs⟩ := rspSetupFromModes_polytime
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  let copies := mode ∘ field 6
  let args := [field 0,field 1,field 2,field 3,field 4,field 5,copies,field 7]
  have hArgs : PolyTimeComputable (fun w => tup (args.map fun g => g w)) := by
    apply UnaryTupleArithmetic.tuple_polytime
    intro g hg
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hField 2
    · exact hField 3
    · exact hField 4
    · exact hField 5
    · exact hMode.comp (hField 6)
    · exact hField 7
  refine ⟨fun w => setup (tup (args.map fun g => g w)),hSetup.comp hArgs,?_⟩
  intro C₀ d κ depth bits cap shapes code
  let fields : Fin 8 → Str :=
    ![unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,tup (shapes.map RSPCopyShape.encode),code]
  let w := tup (List.ofFn fields)
  change setup (tup (args.map fun g => g w)) = _
  simp only [args,copies,List.map_cons,List.map_nil,Function.comp_apply,show ∀ j, field j w = fields j from
    fun j => hF j fields]
  change setup (tup [unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,
    mode (tup (shapes.map RSPCopyShape.encode)),code]) = _
  rw [hm,hs]

end QSampVerif.HNTest
