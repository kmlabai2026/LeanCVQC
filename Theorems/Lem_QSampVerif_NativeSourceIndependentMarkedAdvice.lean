import Theorems.Lem_QSampVerif_NativeSourceFixedCipherAverage
import Theorems.Lem_QSampVerif_NativeSourceDiagnosticAverage

set_option autoImplicit false
set_option maxRecDepth 9300
set_option maxHeartbeats 2950000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity
open scoped Classical BigOperators

/-- One original marked attempt draws its genuine key and encryption
coins independently of the auxiliary diagnosis and continuation choices. -/
abbrev NativeSourceMarkedAdvice (S : QFHEScheme) (κ L : ℕ) :=
  RSPAttemptCipherCoins S κ L × (Fin 8 → Axis) × Qubits 20

noncomputable def nativeSourceMarkedAdviceWeight (S : QFHEScheme) (κ L : ℕ) (a : NativeSourceMarkedAdvice S κ L) : ℝ :=
  nativeSourceCipherWeight S κ L * sourceDiagnosticExactLaw a.2.1 * ((2 : ℝ)^20)⁻¹

private theorem cipherProduct_normalization (S : QFHEScheme) (κ L N : ℕ) :
    (Fintype.card (Fin N → RSPAttemptCipherCoins S κ L) : ℝ) *
      (∏ _ : Fin N, nativeSourceCipherWeight S κ L) = 1 := by
  rw [Fintype.card_fun,Nat.cast_pow,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← mul_pow]
  have h := nativeSourceCipherWeight_sum S κ L
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  rw [h,one_pow]

/-- Split the actual original fair word into its fixed setup and one
independent cipher weight at each literal attempt. -/
theorem sourceOriginalCipherSections_average (S : QFHEScheme) (κ L bits N : ℕ)
    (F : (Fin N → RSPAttemptSetupCoins bits) → (Fin N → RSPAttemptCipherCoins S κ L) → ℝ) :
    rspFairAverage (fun s => F (rspCoinTapeSections S κ L bits N s).1 (rspCoinTapeSections S κ L bits N s).2) =
      (Fintype.card (Fin N → RSPAttemptSetupCoins bits) : ℝ)⁻¹ *
        ∑ setup : Fin N → RSPAttemptSetupCoins bits, ∑ cipher : Fin N → RSPAttemptCipherCoins S κ L,
          (∏ _ : Fin N, nativeSourceCipherWeight S κ L) * F setup cipher := by
  let e := rspCoinTapeSections S κ L bits N
  let A := Fin N → RSPAttemptSetupCoins bits
  let C := Fin N → RSPAttemptCipherCoins S κ L
  let lc := Fintype.card C
  let la := Fintype.card A
  let w : ℝ := ∏ _ : Fin N, nativeSourceCipherWeight S κ L
  have hNorm : (lc : ℝ)*w = 1 := cipherProduct_normalization S κ L N
  have hc : (lc : ℝ) ≠ 0 := by intro h; simp [h] at hNorm
  have hw : (lc : ℝ)⁻¹ = w := by
    apply mul_left_cancel₀ hc
    rw [mul_inv_cancel₀ hc,hNorm]
  have hCard : (2 : ℝ)^(N*rspAttemptCoinWidth S κ L bits) = (la : ℝ)*lc := by
    have h := Fintype.card_congr e
    change Fintype.card (Qubits (N*rspAttemptCoinWidth S κ L bits)) = Fintype.card (A × C) at h
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at h
    exact_mod_cast h
  unfold rspFairAverage
  rw [e.sum_comp (fun z => F z.1 z.2),Fintype.sum_prod_type,hCard,mul_inv_rev,hw,mul_comm w,mul_assoc]
  simp only [Finset.mul_sum]
  rfl

/-- Reassociate the exact auxiliary arrays and original cipher array
into one independent product draw at each original clock slot. -/
theorem sourceMarkedAdviceArrays_average (S : QFHEScheme) (κ L N : ℕ)
    (F : (Fin N → RSPAttemptCipherCoins S κ L) → (Fin N → Fin 8 → Axis) → (Fin N → Qubits 20) → ℝ) :
    (∑ cipher : Fin N → RSPAttemptCipherCoins S κ L, (∏ _ : Fin N, nativeSourceCipherWeight S κ L) *
        ∑ rest : Fin N → Qubits 20, (∏ _ : Fin N, ((2 : ℝ)^20)⁻¹) *
          ∑ axes : Fin N → Fin 8 → Axis, (∏ i, sourceDiagnosticExactLaw (axes i)) * F cipher axes rest) =
      ∑ a : Fin N → NativeSourceMarkedAdvice S κ L, (∏ i, nativeSourceMarkedAdviceWeight S κ L (a i)) *
        F (fun i => (a i).1) (fun i => (a i).2.1) (fun i => (a i).2.2) := by
  let C := Fin N → RSPAttemptCipherCoins S κ L
  let D := Fin N → Fin 8 → Axis
  let T := Fin N → Qubits 20
  let e : (Fin N → NativeSourceMarkedAdvice S κ L) ≃ C × (T × D) :=
    { toFun := fun a => (fun i => (a i).1,fun i => (a i).2.2,fun i => (a i).2.1)
      invFun := fun a i => (a.1 i,a.2.2 i,a.2.1 i)
      left_inv := by intro a; funext i; exact Prod.ext rfl (Prod.ext rfl rfl)
      right_inv := fun a => Prod.ext rfl (Prod.ext rfl rfl) }
  let G (a : C × (T × D)) := (∏ i, nativeSourceMarkedAdviceWeight S κ L (a.1 i,a.2.2 i,a.2.1 i)) * F a.1 a.2.2 a.2.1
  change _ = ∑ a, G (e a)
  rw [e.sum_comp G,Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro cipher _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro rest _
  apply Finset.sum_congr rfl
  intro axes _
  simp only [G,nativeSourceMarkedAdviceWeight,Finset.prod_mul_distrib]
  ring

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
