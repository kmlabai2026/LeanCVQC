import Theorems.Lem_QSampVerif_RSPRequestCodes

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- Count the natural side lengths whose square is still too small. -/
def rspGridSide (demand : ℕ) : ℕ :=
  ((List.range demand).filter fun r => decide (r*r < demand)).length

private theorem range_filter_initial (n k : ℕ) :
    (List.range n).filter (fun j => decide (j < k)) = List.range (min n k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : n < k
    · rw [min_eq_left h.le, min_eq_left h, List.range_succ]
      simp [h]
    · have hb := Nat.le_of_not_gt h
      rw [min_eq_right hb, min_eq_right (hb.trans (Nat.le_succ _))]
      simp [h]

/-- This is the least natural side whose square can hold the required
vertices, including an empty demand. -/
theorem rspGridSide_least (demand : ℕ) :
    demand ≤ rspGridSide demand * rspGridSide demand ∧
      ∀ r < rspGridSide demand, r*r < demand := by
  have hSelf : demand ≤ demand*demand := by
    by_cases h : demand = 0
    · simp [h]
    · have h' : 1 ≤ demand := Nat.pos_of_ne_zero h
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right demand h'
  let existsSide : ∃ r : ℕ, demand ≤ r*r := ⟨demand,hSelf⟩
  let side := Nat.find existsSide
  have hBound : demand ≤ side*side := Nat.find_spec existsSide
  have hSide : side ≤ demand := Nat.find_min' existsSide hSelf
  have hInit (j : ℕ) : j*j < demand ↔ j < side := by
    constructor
    · intro hj
      by_contra h
      have hle : side ≤ j := Nat.le_of_not_gt h
      exact (not_lt_of_ge (hBound.trans (Nat.mul_le_mul hle hle))) hj
    · intro hj
      exact Nat.lt_of_not_ge (Nat.find_min existsSide hj)
  have he : rspGridSide demand = side := by
    unfold rspGridSide
    have hPred : (fun r : ℕ => decide (r*r < demand)) = fun r => decide (r < side) := by
      funext r
      simp only [hInit]
    rw [hPred, range_filter_initial, min_eq_right hSide, List.length_range]
  rw [he]
  exact ⟨hBound, fun j hj => (hInit j).2 hj⟩

theorem rspGridSide_program : HasProgram (fun a : Fin 1 → ℕ => rspGridSide (a 0)) := by
  have hRow : HasProgram (fun a : Fin 2 → ℕ => if a 1*a 1 < a 0 then 1 else 0) :=
    ifLt (mul (argument 1) (argument 1)) (argument 0) (constant 1) (constant 0)
  obtain ⟨row, hRowProgram, hr⟩ := hRow
  obtain ⟨f, hf, hs⟩ := NativeTemplateStream.indexedTupleRows_polytime hRowProgram (argument (0 : Fin 1))
  refine ⟨f,hf,fun a => ?_⟩
  rw [hs]
  simp only [hr]
  have hFirst (j : ℕ) : (Fin.snoc a j : Fin 2 → ℕ) 0 = a 0 := by simp
  have hLast (j : ℕ) : (Fin.snoc a j : Fin 2 → ℕ) 1 = j := by
    change (Fin.snoc a j : Fin 2 → ℕ) (Fin.last 1) = j
    exact @Fin.snoc_last 1 (fun _ => ℕ) j a
  simp only [hFirst, hLast]
  unfold rspGridSide
  generalize List.range (a 0) = rows
  induction rows with
  | nil => rfl
  | cons j rows ih =>
    rw [List.flatMap_cons, ih]
    by_cases h : j*j < a 0 <;> simp [h, unary, List.replicate_succ]

/-- Use the smallest square grid that supplies all graph vertices and meets
the source preparation-defect threshold. Extra computation cells request Z. -/
def rspPaddedModes (d : ℕ) (modes : List RSPComputationMode) : List RSPComputationMode :=
  let r := rspGridSide (max d modes.length)
  modes ++ List.replicate (r*r-modes.length) .computational

theorem rspPaddedModes_length (d : ℕ) (modes : List RSPComputationMode) :
    (rspPaddedModes d modes).length = rspGridSide (max d modes.length) * rspGridSide (max d modes.length) := by
  have hEnough := (rspGridSide_least (max d modes.length)).1
  have hMode := (le_max_right d modes.length).trans hEnough
  simp only [rspPaddedModes,List.length_append,List.length_replicate]
  omega

theorem rspPaddedModes_defect_le (d : ℕ) (modes : List RSPComputationMode) : d ≤ (rspPaddedModes d modes).length := by
  rw [rspPaddedModes_length]
  exact (le_max_left d modes.length).trans (rspGridSide_least _).1

theorem rspGridSide_pos (d : ℕ) (modes : List RSPComputationMode) (hd : 0 < d) :
    0 < rspGridSide (max d modes.length) := by
  have h := rspPaddedModes_defect_le d modes
  rw [rspPaddedModes_length] at h
  by_contra hp
  have he : rspGridSide (max d modes.length) = 0 := by omega
  simp [he] at h
  omega

/-- Compute the square-grid side and append the original computational-basis
padding from the unpadded public mode word and the defect threshold. -/
theorem rspPaddedModeWord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (d : ℕ) (modes : List RSPComputationMode),
      f (tup [unary d,rspModeWord modes]) =
        tup [unary (rspGridSide (max d modes.length)),rspModeWord (rspPaddedModes d modes)] := by
  obtain ⟨demand,hDemand,hd⟩ := add (argument (0 : Fin 2)) (sub (argument 1) (argument 0))
  obtain ⟨grid,hGrid,hg⟩ := rspGridSide_program
  obtain ⟨padding,hPadding,hp⟩ := sub (mul (argument (0 : Fin 2)) (argument 0)) (argument 1)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let count := (fun w : Str => unary w.length) ∘ field 1
  have hCount : PolyTimeComputable count := unaryLength_polytime.comp (hField 1)
  let threshold := demand ∘ (fun w => tup [field 0 w,count w])
  have hThreshold : PolyTimeComputable threshold := hDemand.comp ((hField 0).tup2 hCount)
  let side := grid ∘ selfDelim ∘ threshold
  have hSide : PolyTimeComputable side := hGrid.comp (StringTransducers.selfDelim_polytime.comp hThreshold)
  let extra := padding ∘ (fun w => tup [side w,count w])
  have hExtra : PolyTimeComputable extra := hPadding.comp (hSide.tup2 hCount)
  let zeroes := StringTransducers.rewriteBits [] [] (fun _ => [false])
  have hZeroes : PolyTimeComputable zeroes := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => tup [side w,field 1 w ++ zeroes (extra w)], hSide.tup2 ((hField 1).append (hZeroes.comp hExtra)), ?_⟩
  intro d modes
  let w := tup [unary d,rspModeWord modes]
  let r := rspGridSide (max d modes.length)
  have h₀ : field 0 w = unary d := hF 0 ![unary d,rspModeWord modes]
  have h₁ : field 1 w = rspModeWord modes := hF 1 ![unary d,rspModeWord modes]
  have hCEq : count w = unary modes.length := by simp [count,h₁,rspModeWord]
  have hThresholdEq : threshold w = unary (max d modes.length) := by
    dsimp only [threshold,Function.comp_apply]
    rw [h₀,hCEq]
    have he := hd ![d,modes.length]
    change demand (tup [unary d,unary modes.length]) = unary (d+(modes.length-d)) at he
    exact he.trans (congrArg unary (by omega))
  have hSideEq : side w = unary r := by
    dsimp only [side,Function.comp_apply]
    rw [hThresholdEq]
    simpa [input, List.ofFn_succ, tup, r] using hg ![max d modes.length]
  have hExtraEq : extra w = unary (r*r-modes.length) := by
    dsimp only [extra,Function.comp_apply]
    rw [hSideEq,hCEq]
    exact hp ![r,modes.length]
  change tup [side w,field 1 w ++ zeroes (extra w)] = _
  rw [hSideEq,h₁,hExtraEq]
  simp [rspPaddedModes,rspModeWord,RSPComputationMode.codeBit,zeroes,StringTransducers.rewriteBits,
    unary,List.flatMap_replicate,r]

end QSampVerif.HNTest
