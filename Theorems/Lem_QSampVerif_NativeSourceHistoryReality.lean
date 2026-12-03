import Theorems.Lem_QSampVerif_NativeSourceComplexTimeline

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8300

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical Matrix

/-- Tracing out the rest of the live chart preserves Hermiticity on
every protected original history. -/
theorem referenceMarginal_isHermitian {n m : ℕ} (e : Fin n ↪ Fin m)
    (ρ : Matrix (Qubits m) (Qubits m) ℂ) (h : ρ.IsHermitian) :
    (referenceMarginal e ρ).IsHermitian := by
  change (referenceMarginal e ρ)ᴴ = _
  ext x y
  simp only [Matrix.conjTranspose_apply,referenceMarginal,Matrix.of_apply,star_sum]
  apply Finset.sum_congr rfl
  intro r _
  exact congrFun (congrFun h.eq _) _

private theorem trace_mul_isReal {X : Type*} [Fintype X] (E ρ : Matrix X X ℂ)
    (hE : E.IsHermitian) (hρ : ρ.IsHermitian) :
    (E*ρ).trace = ((E*ρ).trace.re : ℂ) := by
  have hc : star (E*ρ).trace = (E*ρ).trace := by
    rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hρ.eq,hE.eq,Matrix.trace_mul_comm]
  have hi : (E*ρ).trace.im = 0 := (Complex.conj_eq_iff_im).mp hc
  apply Complex.ext
  · rfl
  · exact hi

/-- The complex chronological observable evaluates to its real part
on any Hermitian block family and Hermitian final effects. This includes
the difference of the two physical challenged contexts. -/
theorem nativeSourceHistoryObservableComplex_isReal (n k : ℕ)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (hEffect : ∀ log, (effect log).IsHermitian)
    (x : NativeSourcePublicState n k) (hx : ∀ log, (x log).IsHermitian) :
    nativeSourceHistoryObservableComplex n k effect x =
      ((nativeSourceHistoryObservable n k effect x) : ℂ) := by
  rw [← nativeSourceHistoryObservableComplex_re]
  simp only [nativeSourceHistoryObservableComplex,Finsupp.lsum_apply,Finsupp.sum,LinearMap.coe_mk,
    AddHom.coe_mk,Complex.re_sum,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro log _
  exact trace_mul_isReal _ _ (hEffect log) (referenceMarginal_isHermitian _ _ (hx log))

end QSampVerif.HNTest.NativeLabel
