import Theorems.Lem_QSampVerif_NativeSourceIndependentMarkedAdvice
import Theorems.Lem_QSampVerif_NativeSourceMarkedAuxiliaryAverage
import Theorems.Lem_QSampVerif_NativeSourceIdealTwirlDyad

set_option autoImplicit false
set_option maxRecDepth 7800
set_option maxHeartbeats 1900000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativePacket
open scoped Classical

/-- The independent sparse advice gives the genuine joint ideal draw
of the cipher and twirl. The unused diagnosis and continuation bits
are summed using their original probabilities. -/
theorem nativeSourceMarkedAdvice_idealAverage {T : Type*} [AddCommMonoid T] [Module ℝ T]
    (S : QFHEScheme) (κ L : ℕ) (F : RSPAttemptCipherCoins S κ L → IdealTwirlCoins → T) :
    let twirl (z : Qubits 20) := (z (packetWire 19 1 0),nativeTwirlTapePrefix (18 : Fin 19) (z ∘ coreWire 19 1))
    (∑ a : NativeSourceMarkedAdvice S κ L, nativeSourceMarkedAdviceWeight S κ L a • F a.1 (twirl a.2.2)) =
      ∑ cipher : RSPAttemptCipherCoins S κ L, ∑ q : IdealTwirlCoins,
        nativeSourceRetainedAdviceWeight S κ L (.inl false) • F cipher q := by
  intro twirl
  let C := RSPAttemptCipherCoins S κ L
  let R := Fin 8 → Axis
  let w := nativeSourceCipherWeight S κ L
  let p := ((2 : ℝ)^20)⁻¹
  let t := (1/2 : ℝ)^19
  have hAxes : (∑ a : R, sourceDiagnosticExactLaw a) = 1 := by
    simp only [R,sourceDiagnosticExactLaw,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,one_div]
    exact mul_inv_cancel₀ (by positivity)
  let term (c : C) (a : R) (z : Qubits 20) :=
    (w*sourceDiagnosticExactLaw a*p) • F c (twirl z)
  change (∑ a : C × (R × Qubits 20), term a.1 a.2.1 a.2.2) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  calc
    _ = ∑ a : R, ∑ z : Qubits 20, term c a z := Fintype.sum_prod_type _
    _ = w • ∑ a : R, sourceDiagnosticExactLaw a • (p • ∑ z : Qubits 20, F c (twirl z)) := by
      simp only [term,Finset.smul_sum,smul_smul,mul_assoc]
    _ = w • (p • ∑ z : Qubits 20, F c (twirl z)) := by rw [← Finset.sum_smul,hAxes,one_smul]
    _ = w • (t • ∑ q : IdealTwirlCoins, F c q) := congrArg (w • ·) (nativeSourceIdealMarkedRest_average (F c))
    _ = _ := by rw [smul_smul,mul_comm w t,nativeSourceIdealWeights S κ L,Finset.smul_sum]

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
