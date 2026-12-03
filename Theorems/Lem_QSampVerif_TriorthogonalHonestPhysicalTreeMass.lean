import Theorems.Lem_QSampVerif_TriorthogonalHonestPhysicalTree

set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode

private theorem trace_scaled_term {E : Type*} [Fintype E] (F : E → ℂ) (h : (∑ e, ‖F e‖ ^ 2) = 1)
    (c z w : ℂ) : (∑ e, ((c * F e) * z) * star ((c * F e) * w)) = (c * star c) * (z * star w) := by
  have hS (e : E) : F e * star (F e) = ((‖F e‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.sq_norm]
    exact Complex.mul_conj _
  calc
    _ = ∑ e, ((c * star c) * (z * star w)) * (F e * star (F e)) := by
      apply Finset.sum_congr rfl
      intro e _
      simp only [star_mul]
      ring
    _ = _ := by rw [← Finset.mul_sum]; simp only [hS, ← Complex.ofReal_sum, h, Complex.ofReal_one, mul_one]

/-- After physically tracing the decoder's unused outputs at every level,
one accepted original report leaves precisely its subnormalized ideal
ccz state authenticated by the three resulting verifier keys. -/
theorem honestCCZTreePhysical_rootDensity {v d : ℕ} (π : Equiv.Perm (Positions v))
    (T : HonestCCZTree v d) (raw : HonestCCZTreeReports v d) (k : RegisterKeys v 3) (c : ℂ)
    (h : honestCCZTreeTrace π T raw = some (k,c)) (a b : RegisterBasis v 3) :
    (∑ e, (honestCCZTreePhysical π T raw e).elim 0 (fun out => columnDyad out.2 a b)) =
      (c * star c) * columnDyad (authenticatedMagicColumn π k) a b := by
  have hCert := honestCCZTreePhysical_certificate π T raw
  rw [h] at hCert
  obtain ⟨env,hWeight,hPhys⟩ := hCert
  simp only [hPhys, Option.elim_some, columnDyad, Pi.smul_apply, smul_eq_mul]
  exact trace_scaled_term env hWeight c (authenticatedMagicColumn π k a) (authenticatedMagicColumn π k b)

/-- The exact accepted mass of the literal iterative preparation circuit,
including every original report and every internal discarded basis word. -/
theorem honestCCZTreePhysical_totalMass {v d : ℕ} (π : Equiv.Perm (Positions v)) (T : HonestCCZTree v d) :
    (∑ raw, ∑ e, (honestCCZTreePhysical π T raw e).elim 0
      (fun out => ∑ a, ‖out.2 a‖ ^ 2)) = 1 := by
  have hw (raw : HonestCCZTreeReports v d) :
      (∑ e, (honestCCZTreePhysical π T raw e).elim 0 (fun out => ∑ a, ‖out.2 a‖ ^ 2)) =
        acceptedTraceWeight (honestCCZTreeTrace π T raw) := by
    have hCert := honestCCZTreePhysical_certificate π T raw
    cases h : honestCCZTreeTrace π T raw with
    | none =>
      rw [h] at hCert
      simp only [hCert, Option.elim_none, Finset.sum_const_zero, acceptedTraceWeight]
    | some out =>
      rw [h] at hCert
      obtain ⟨env,hWeight,hPhys⟩ := hCert
      simp only [hPhys, Option.elim_some, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum,
        authenticatedMagicColumn_weight, mul_one, hWeight, acceptedTraceWeight]
  exact (Finset.sum_congr rfl (fun raw _ => hw raw)).trans (honestCCZTreeTrace_totalWeight π T)

end QSampVerif.TriorthogonalCCZ
