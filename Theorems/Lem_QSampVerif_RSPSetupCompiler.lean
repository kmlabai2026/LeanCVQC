import Theorems.Lem_QSampVerif_RSPPublicSetup
import Theorems.Lem_QSampVerif_RSPGrid

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- Set up the source phase from the prescribed graph-vertex modes. The
extra square-grid vertices are the paper's unused computational preparations. -/
def rspSetupFromModes (C₀ d κ depth bits cap : ℕ) (modes : List RSPComputationMode) (evalCode : Str) : RSPPublicSetup where
  calibration := C₀
  defect := d
  security := κ
  depth := depth
  bits := bits
  side := rspGridSide (max d modes.length)
  modes := rspPaddedModes d modes
  evalCode := evalCode
  messageCap := cap

theorem rspSetupFromModes_valid (C₀ d κ depth bits cap : ℕ) (mode : List RSPComputationMode) (evalCode : Str)
    (hC : 1 ≤ C₀) (hd : 0 < d) : (rspSetupFromModes C₀ d κ depth bits cap mode evalCode).Valid :=
  ⟨hC, hd, rspPaddedModes_defect_le d mode, rspGridSide_pos d mode hd, rspPaddedModes_length d mode⟩

/-- Assemble the source verifier's internal setup encoding in polynomial
time, including the effective lattice side and padded mode list. -/
theorem rspSetupFromModes_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (C₀ d κ depth bits cap : ℕ) (modes : List RSPComputationMode) (code : Str),
      f (tup [unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,rspModeWord modes,code]) =
        (rspSetupFromModes C₀ d κ depth bits cap modes code).encode := by
  obtain ⟨grid,hGrid,hg⟩ := rspPaddedModeWord_polytime
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  choose read hRead hr using (fun j : Fin 2 => tupField_polytime j)
  let padding := grid ∘ (fun w => tup [field 1 w,field 6 w])
  have hPadding : PolyTimeComputable padding := hGrid.comp ((hField 1).tup2 (hField 6))
  let side := read 0 ∘ padding
  let modes := read 1 ∘ padding
  have hSide : PolyTimeComputable side := (hRead 0).comp hPadding
  have hModes : PolyTimeComputable modes := (hRead 1).comp hPadding
  let count := (fun w : Str => unary w.length) ∘ modes
  have hCount : PolyTimeComputable count := unaryLength_polytime.comp hModes
  let numerals (w : Str) := tup [field 0 w,count w,field 1 w,field 2 w,field 3 w,field 4 w]
  have hNums : PolyTimeComputable numerals := by
    apply tuple_polytime [field 0,count,field 1,field 2,field 3,field 4]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hCount
    · exact hField 1
    · exact hField 2
    · exact hField 3
    · exact hField 4
  refine ⟨fun w => tup [numerals w,side w,modes w,field 7 w,field 5 w],
    tuple_polytime [numerals,side,modes,field 7,field 5] ?_, ?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hNums
    · exact hSide
    · exact hModes
    · exact hField 7
    · exact hField 5
  · intro C₀ d κ depth bits cap original code
    let p := rspSetupFromModes C₀ d κ depth bits cap original code
    let a : Fin 8 → Str := ![unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,rspModeWord original,code]
    let w := tup (List.ofFn a)
    have hGet (j : Fin 8) : field j w = a j := hF j a
    have hPad : padding w = tup [unary p.side,rspModeWord p.modes] := by
      dsimp only [padding,Function.comp_apply]
      rw [hGet,hGet]
      exact hg d original
    have hSide' : side w = unary p.side := by
      change read 0 (padding w) = _
      rw [hPad]
      exact hr 0 ![unary p.side,rspModeWord p.modes]
    have hModes' : modes w = rspModeWord p.modes := by
      change read 1 (padding w) = _
      rw [hPad]
      exact hr 1 ![unary p.side,rspModeWord p.modes]
    have hCount' : count w = unary p.modes.length := by
      change unary (modes w).length = _
      rw [hModes']
      simp [rspModeWord]
    change tup [numerals w,side w,modes w,field 7 w,field 5 w] = _
    simp only [numerals,hGet,hSide',hModes',hCount']
    rfl

end QSampVerif.HNTest
