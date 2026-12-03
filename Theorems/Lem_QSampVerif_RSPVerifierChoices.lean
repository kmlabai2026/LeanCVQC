import Theorems.Lem_QSampVerif_RSPRationalCoinMachine
import Theorems.Lem_QSampVerif_RSPParameterComplexity

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity UnaryTupleArithmetic

/-- The keep/test branch has a uniform polynomial-time program on the
actual unary verifier parameters and fair-coin field. -/
theorem rspChoosePreparation_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (C₀ K d : ℕ) {bits : ℕ} (coin : Qubits bits), 1 ≤ C₀ → 0 < d → d ≤ K →
      f (tup [unary C₀, unary K, unary d, List.ofFn coin]) = [rspChoosePreparation C₀ K d coin] := by
  obtain ⟨compare, hCompare, hCompareSpec⟩ := RationalCoinMachine.compare_polytime
  obtain ⟨den, hDen, hDenSpec⟩ := rspKeepDenominator_program
  obtain ⟨num, hNum, hNumSpec⟩ := rspKeepNumerator_program
  obtain ⟨first, hFirst, hFirstSpec⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨second, hSecond, hSecondSpec⟩ := TupleFieldEmitter.extractField_polytime 1
  obtain ⟨third, hThird, hThirdSpec⟩ := TupleFieldEmitter.extractField_polytime 2
  obtain ⟨fourth, hFourth, hFourthSpec⟩ := TupleFieldEmitter.extractField_polytime 3
  let pack (w : Str) := tup [first w, second w, third w]
  have hPack : PolyTimeComputable pack := by
    apply tuple_polytime [first, second, third]
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hFirst
    · exact hSecond
    · exact hThird
  let frame := TicketWordAssembly.affineField 1 0
  have hFrame (p : ℕ) : frame (unary p) = encNat p := by
    unfold frame
    rw [TicketWordAssembly.affineField_spec, Nat.one_mul, Nat.add_zero]
  refine ⟨fun w => compare (frame (den (pack w)) ++ (frame (num (pack w)) ++ fourth w)), ?_, ?_⟩
  · apply hCompare.comp
    exact ((TicketWordAssembly.affineField_polytime _ _).comp (hDen.comp hPack)).append
      (((TicketWordAssembly.affineField_polytime _ _).comp (hNum.comp hPack)).append hFourth)
  · intro C₀ K d bits coin hC hd hdK
    let w := tup [unary C₀, unary K, unary d, List.ofFn coin]
    let raw := List.ofFn coin
    let a : Fin 3 → ℕ := ![C₀, K, d]
    have h₀ : first w = unary C₀ := hFirstSpec [] rfl (unary C₀) (tup [unary K, unary d, raw])
    have h₁ : second w = unary K := by
      have h := hSecondSpec [unary C₀] rfl (unary K) (tup [unary d, raw])
      simpa only [w, tup, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, raw] using h
    have h₂ : third w = unary d := by
      have h := hThirdSpec [unary C₀, unary K] rfl (unary d) (selfDelim raw)
      simpa only [w, tup, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, raw] using h
    have h₃ : fourth w = raw := by
      have h := hFourthSpec [unary C₀, unary K, unary d] rfl raw []
      simpa only [w, tup, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, raw] using h
    have hFields : pack w = input a := by
      unfold pack
      rw [h₀, h₁, h₂]
      rfl
    have hBound : rspKeepNumerator K d < rspKeepDenominator C₀ K d :=
      rspKeepNumerator_lt_denominator C₀ K d hC (hd.trans_le hdK) hdK
    have hPositive : 0 < rspKeepDenominator C₀ K d := Nat.zero_lt_of_lt hBound
    change compare (frame (den (pack w)) ++ (frame (num (pack w)) ++ fourth w)) = _
    rw [hFields, hDenSpec, hNumSpec, h₃]
    change compare (frame (unary (rspKeepDenominator C₀ K d)) ++
      (frame (unary (rspKeepNumerator K d)) ++ raw)) = _
    rw [hFrame, hFrame, hCompareSpec _ _ _ hBound]
    change [RationalCoinMachine.compare _ (List.ofFn coin) _] = _
    rw [RationalCoinMachine.compare_ofFn, ← rspChoosePreparationStreaming_eq C₀ K d coin hC hd hdK]
    unfold rspChoosePreparationStreaming
    rw [if_neg hPositive.ne', if_neg (not_le_of_gt hBound)]

end QSampVerif.HNTest
