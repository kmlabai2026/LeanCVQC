import Theorems.Lem_QSampVerif_NativeSourceOriginalRecordPlacement
import Theorems.Lem_QSampVerif_NativeSourceIndependentMarkedAdvice

set_option autoImplicit false
set_option maxRecDepth 9200
set_option maxHeartbeats 2200000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity
open scoped Classical BigOperators

/-- Retyping an original outcome for a placed prover round preserves its
complete measured word. -/
theorem nativeSourceRawWord_place {n m : ℕ} (core : Fin n ↪ Fin m) (B : RoundStep n) (raw : Qubits B.outW.length) :
    List.ofFn (raw ∘ Fin.cast (placeSourceRound_report_length core B)) = List.ofFn raw := by
  generalize placeSourceRound_report_length core B = h
  generalize (placeSourceRound core B).outW.length = k at h ⊢
  subst k
  rfl

/-- The original reply sum can be indexed by its two placed measured
words with the same auxiliary branch between them. -/
theorem nativeSourceScheduledReplySum {n : ℕ} {P : Prover} (j : ℕ) (core : Fin P.n ↪ Fin n)
    {T : Type*} [AddCommMonoid T]
    (F : Qubits (placeSourceRound core (markedOriginalStep P (2*j))).outW.length → (Bool × Qubits 9) →
      Qubits (placeSourceRound core (markedOriginalStep P (2*j+1))).outW.length → T) :
    (∑ p : ScheduledHistoryReport P j, F (p.1 ∘ Fin.cast (placeSourceRound_report_length core (markedOriginalStep P (2*j))))
      p.2.1 (p.2.2 ∘ Fin.cast (placeSourceRound_report_length core (markedOriginalStep P (2*j+1))))) =
      ∑ u, ∑ a, ∑ v, F u a v := by
  let A := markedOriginalStep P (2*j)
  let B := markedOriginalStep P (2*j+1)
  let eA := (finCongr (placeSourceRound_report_length core A).symm).arrowCongr (Equiv.refl Bool)
  let eB := (finCongr (placeSourceRound_report_length core B).symm).arrowCongr (Equiv.refl Bool)
  let e := eA.prodCongr ((Equiv.refl (Bool × Qubits 9)).prodCongr eB)
  change (∑ p, F (e p).1 (e p).2.1 (e p).2.2) = _
  rw [e.sum_comp (fun p => F p.1 p.2.1 p.2.2),Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _

/-- When only one original auxiliary sign and report can occur, its
value can be inserted directly inside the two measured reply sums. -/
theorem nativeSourceOneAuxiliary_sum {A B R T : Type*} [Fintype A] [Fintype B] [Fintype R] [AddCommMonoid T]
    (r₀ : R) (F : A → B → T) :
    (∑ a : A, ∑ r : R, ∑ b : B, if r = r₀ then F a b else 0) = ∑ a : A, ∑ b : B, F a b := by
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp

/-- The independent auxiliary diagnosis axes and continuation bits can
be discarded at a native real attempt, where neither is read. -/
theorem nativeSourceMarkedAdvice_realAverage {T : Type*} [AddCommMonoid T] [Module ℝ T]
    (S : QFHEScheme) (κ L : ℕ) (F : RSPAttemptCipherCoins S κ L → T) :
    (∑ a : NativeSourceMarkedAdvice S κ L, nativeSourceMarkedAdviceWeight S κ L a • F a.1) =
      ∑ c : RSPAttemptCipherCoins S κ L, nativeSourceCipherWeight S κ L • F c := by
  have hAxes : (∑ fresh : Fin 8 → Axis, sourceDiagnosticExactLaw fresh) = 1 := by
    simp only [sourceDiagnosticExactLaw,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,one_div]
    exact mul_inv_cancel₀ (by positivity)
  have hRest : ((2 : ℝ)^20)⁻¹ * (Fintype.card (Qubits 20) : ℝ) = 1 := by
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
    exact inv_mul_cancel₀ (by positivity)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro cipher _
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ fresh : Fin 8 → Axis, (nativeSourceCipherWeight S κ L * sourceDiagnosticExactLaw fresh) • F cipher := by
      apply Finset.sum_congr rfl
      intro fresh _
      simp only [nativeSourceMarkedAdviceWeight,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
      apply congrArg (fun t : ℝ => t • F cipher)
      calc
        _ = (nativeSourceCipherWeight S κ L * sourceDiagnosticExactLaw fresh) *
            (((2 : ℝ)^20)⁻¹ * Fintype.card (Qubits 20)) := by ring
        _ = _ := by rw [hRest,mul_one]
    _ = _ := by rw [← Finset.sum_smul,← Finset.mul_sum,hAxes,mul_one]

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
