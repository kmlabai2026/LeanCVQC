import Theorems.Lem_QSampVerif_NativeSourceHistoryCurrentAverage

set_option autoImplicit false
set_option maxRecDepth 9200
set_option maxHeartbeats 2250000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators Classical

private theorem sourceOriginalBlocks_average (N W : ℕ) (f : (Fin N → Qubits W) → ℝ) :
    (rspFairAverage fun s => f (rspCoinTapeBlocks N W s)) =
      ∑ b : Fin N → Qubits W, (∏ _ : Fin N, ((2 : ℝ)^W)⁻¹) * f b := by
  unfold rspFairAverage
  rw [(rspCoinTapeBlocks N W).sum_comp f,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← inv_pow]
  rw [Nat.mul_comm N W,pow_mul]

/-- The fair-seed law decomposes into independent original and auxiliary
attempt blocks and independent rounded entries at all retained slots. -/
theorem sourceHistoryInputs_productAverage {rounds K bits : ℕ} (S : QFHEScheme) (κ L d : ℕ)
    (F : NativeSourceHistoryInputs rounds K bits → ℝ) :
    let W := rspAttemptCoinWidth S κ L bits
    let original := rounds*W
    (rspFairAverage fun s : Qubits (protectedWidth original rounds bits) =>
      ∑ z : Fin K → Bool × Option SourceDefectFamily, (∏ j, sourceTapeEntryWeight K bits d (z j)) *
        F (NativeSourceHistoryInputs.ofBlocks (List.ofFn (sourceProtectedCoinBlocks original rounds bits s).1)
          (sourceTapeOfEntries z) (sourceProtectedCoinBlocks original rounds bits s).2)) =
      ∑ aux : Fin rounds → Qubits (sourceAuxBlockWidth bits), (∏ _ : Fin rounds, ((2 : ℝ)^sourceAuxBlockWidth bits)⁻¹) *
        ∑ z : Fin K → Bool × Option SourceDefectFamily, (∏ j, sourceTapeEntryWeight K bits d (z j)) *
          ∑ blocks : Fin rounds → Qubits W, (∏ _ : Fin rounds, ((2 : ℝ)^W)⁻¹) * F (sourceHistoryOfBlocks S κ L blocks z aux) := by
  intro W original
  let e := rspCoinTapeBlocks rounds W
  let f (s : Qubits original) (aux : Fin rounds → Qubits (sourceAuxBlockWidth bits)) :=
    ∑ z : Fin K → Bool × Option SourceDefectFamily, (∏ j, sourceTapeEntryWeight K bits d (z j)) * F (sourceHistoryOfBlocks S κ L (e s) z aux)
  have hf (s : Qubits original) (aux : Fin rounds → Qubits (sourceAuxBlockWidth bits)) :
      f s aux = ∑ z : Fin K → Bool × Option SourceDefectFamily, (∏ j, sourceTapeEntryWeight K bits d (z j)) *
        F (NativeSourceHistoryInputs.ofBlocks (List.ofFn s) (sourceTapeOfEntries z) aux) := by
    dsimp only [f,sourceHistoryOfBlocks,e]
    rw [Equiv.symm_apply_apply]
  simp_rw [← hf]
  rw [sourceProtectedCoinBlocks_average original rounds bits f]
  let G (blocks : Fin rounds → Qubits W) :=
    ∑ aux : Fin rounds → Qubits (sourceAuxBlockWidth bits), (∏ _ : Fin rounds, ((2 : ℝ)^sourceAuxBlockWidth bits)⁻¹) *
      ∑ z : Fin K → Bool × Option SourceDefectFamily, (∏ j, sourceTapeEntryWeight K bits d (z j)) * F (sourceHistoryOfBlocks S κ L blocks z aux)
  change (rspFairAverage fun s => G (e s)) = _
  rw [sourceOriginalBlocks_average rounds W G]
  unfold G
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro aux _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro blocks _
  ring

/-- An equality proved at each fixed auxiliary and mark tape transports
to the physical fair seed law with the same common scalar. -/
theorem sourceHistoryInputs_liftRate {rounds K bits : ℕ} {A : Type*} [Fintype A]
    (S : QFHEScheme) (κ L d : ℕ) (seed : A → NativeSourceHistoryInputs rounds K bits) (w rate : ℝ)
    (F G : NativeSourceHistoryInputs rounds K bits → ℝ) :
    let W := rspAttemptCoinWidth S κ L bits
    let original := rounds*W
    (∀ H : NativeSourceHistoryInputs rounds K bits → ℝ,
      w * (∑ a, H (seed a)) = rspFairAverage fun s : Qubits (protectedWidth original rounds bits) =>
        ∑ z : Fin K → Bool × Option SourceDefectFamily, (∏ j, sourceTapeEntryWeight K bits d (z j)) *
          H (NativeSourceHistoryInputs.ofBlocks (List.ofFn (sourceProtectedCoinBlocks original rounds bits s).1)
            (sourceTapeOfEntries z) (sourceProtectedCoinBlocks original rounds bits s).2)) →
    (∀ (aux : Fin rounds → Qubits (sourceAuxBlockWidth bits)) (z : Fin K → Bool × Option SourceDefectFamily),
      (∑ blocks : Fin rounds → Qubits W, (∏ _ : Fin rounds, ((2 : ℝ)^W)⁻¹) * F (sourceHistoryOfBlocks S κ L blocks z aux)) =
        rate * ∑ blocks : Fin rounds → Qubits W, (∏ _ : Fin rounds, ((2 : ℝ)^W)⁻¹) * G (sourceHistoryOfBlocks S κ L blocks z aux)) →
    w * (∑ a, F (seed a)) = rate * (w * ∑ a, G (seed a)) := by
  intro W original hSeed hRate
  rw [hSeed F,hSeed G,sourceHistoryInputs_productAverage S κ L d F,sourceHistoryInputs_productAverage S κ L d G]
  let prefixWeight (aux : Fin rounds → Qubits (sourceAuxBlockWidth bits)) : ℝ :=
    ∏ _ : Fin rounds, ((2 : ℝ)^sourceAuxBlockWidth bits)⁻¹
  let markWeight (z : Fin K → Bool × Option SourceDefectFamily) := ∏ j, sourceTapeEntryWeight K bits d (z j)
  let runWeight (blocks : Fin rounds → Qubits W) : ℝ := ∏ _ : Fin rounds, ((2 : ℝ)^W)⁻¹
  calc
    _ = ∑ aux, prefixWeight aux * ∑ z, markWeight z *
        (rate * ∑ blocks, runWeight blocks * G (sourceHistoryOfBlocks S κ L blocks z aux)) := by
      apply Finset.sum_congr rfl
      intro aux _
      apply congrArg (prefixWeight aux * ·)
      apply Finset.sum_congr rfl
      intro z _
      exact congrArg (markWeight z * ·) (hRate aux z)
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro aux _
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro blocks _
      ring

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
