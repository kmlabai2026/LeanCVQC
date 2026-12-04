import Theorems.Lem_QSampVerif_CCZNativePacketTwirl
import Theorems.Lem_QSampVerif_CCZPacketBankLayout
import Theorems.Lem_QSampVerif_NativePacketUniformReference

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

theorem padConjugationAverage_reindex {A B P Q : Type}
    [Fintype A] [Fintype B] [Fintype P] [Fintype Q] (chart : A ≃ B) (key : P ≃ Q)
    (D : Q → Matrix B B ℂ) (ρ : Matrix A A ℂ) :
    let ρ' := ρ.submatrix chart.symm chart.symm
    (Fintype.card P : ℂ)⁻¹ • (∑ p : P,
      let U := (D (key p)).submatrix chart chart
      U * ρ * Uᴴ) =
      ((Fintype.card Q : ℂ)⁻¹ • (∑ q : Q, D q * ρ' * (D q)ᴴ)).submatrix chart chart := by
  intro ρ'
  have hρ : ρ = ρ'.submatrix chart chart := by
    ext a d
    change ρ a d = ρ (chart.symm (chart a)) (chart.symm (chart d))
    rw [chart.symm_apply_apply,chart.symm_apply_apply]
  have hPoint (p : P) :
      (D (key p)).submatrix chart chart * ρ * ((D (key p)).submatrix chart chart)ᴴ =
        (D (key p) * ρ' * (D (key p))ᴴ).submatrix chart chart := by
    rw [hρ,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  simp only [hPoint]
  rw [Fintype.card_congr key]
  ext a d
  simp only [Matrix.submatrix_apply,Matrix.smul_apply,Matrix.sum_apply]
  rw [key.sum_comp (fun q => (D q * ρ' * (D q)ᴴ) (chart a) (chart d))]

/-- A uniformly padded bank has the exact mixed packet reference,
independent of its packet index type. The outside marginal is preserved. -/
theorem packetBankPadMatrix_indexed_average {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R] {v : ℕ}
    (π : Equiv.Perm (Positions v)) (ρ : Matrix ((I → Report v) × R) ((I → Report v) × R) ℂ) :
    (Fintype.card (I → Pad (Positions v)) : ℂ)⁻¹ • (∑ p : I → Pad (Positions v),
      let D := packetBankPadMatrix π p ⊗ₖ (1 : Matrix R R ℂ)
      D * ρ * Dᴴ) = liveReference (I → Report v) (traceExtracted ρ) := by
  let n := Fintype.card I
  let f := Fintype.equivFin I
  let chart₀ := f.arrowCongr (Equiv.refl (Report v))
  let chart := chart₀.prodCongr (Equiv.refl R)
  let key := f.arrowCongr (padComponents (Positions v)).symm
  let ρ' := ρ.submatrix chart.symm chart.symm
  let D (q : Fin n → Report v × Report v) :=
    packetBankPadMatrix π (padComponents (Positions v) ∘ q) ⊗ₖ (1 : Matrix R R ℂ)
  have hPad (p : I → Pad (Positions v)) :
      packetBankPadMatrix π p ⊗ₖ (1 : Matrix R R ℂ) = (D (key p)).submatrix chart chart := by
    let q := padComponents (Positions v) ∘ key p
    have hKey : q ∘ f = p := by
      funext i
      change padComponents _ ((padComponents _).symm (p (f.symm (f i)))) = p i
      rw [Equiv.apply_symm_apply,f.symm_apply_apply]
    have h := packetBankPadMatrix_relabel f π q
    rw [hKey] at h
    ext a d
    have hEntry := congrArg (fun M => M a.1 d.1) h
    change packetBankPadMatrix π p a.1 d.1 * (1 : Matrix R R ℂ) a.2 d.2 =
      packetBankPadMatrix π q (a.1 ∘ f.symm) (d.1 ∘ f.symm) * (1 : Matrix R R ℂ) a.2 d.2
    exact congrArg (· * (1 : Matrix R R ℂ) a.2 d.2) hEntry.symm
  simp only [hPad]
  rw [padConjugationAverage_reindex chart key D ρ]
  have hAverage : (Fintype.card (Fin n → Report v × Report v) : ℂ)⁻¹ •
      (∑ q : Fin n → Report v × Report v, D q * ρ' * (D q)ᴴ) =
      liveReference (Fin n → Report v) (traceExtracted ρ') :=
    packetBankPadMatrix_permuted_average v n π ρ'
  rw [hAverage]
  have hTrace : traceExtracted ρ' = traceExtracted ρ := by
    ext r t
    change (∑ p : Fin n → Report v, ρ (chart₀.symm p,r) (chart₀.symm p,t)) = ∑ p : I → Report v, ρ (p,r) (p,t)
    exact chart₀.symm.sum_comp (fun p => ρ (p,r) (p,t))
  rw [hTrace]
  ext a d
  have hCard : Fintype.card (I → Report v) = Fintype.card (Fin n → Report v) := Fintype.card_congr chart₀
  simp only [liveReference,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.smul_apply]
  change ((Fintype.card (Fin n → Report v) : ℂ)⁻¹ * (1 : Matrix (Fin n → Report v) (Fin n → Report v) ℂ)
      (chart₀ a.1) (chart₀ d.1)) * traceExtracted ρ a.2 d.2 =
    ((Fintype.card (I → Report v) : ℂ)⁻¹ * (1 : Matrix (I → Report v) (I → Report v) ℂ) a.1 d.1) *
      traceExtracted ρ a.2 d.2
  rw [hCard,Matrix.one_apply,Matrix.one_apply]
  simp only [chart₀.injective.eq_iff]

/-- The packet pad average is equivariant under a carried register
reindex and under any bijection of the independent original keys. -/
theorem packetBankPadMatrix_indexed_average_on {A I R P : Type}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R] [Fintype P] {v : ℕ}
    (π : Equiv.Perm (Positions v)) (E : A ≃ (I → Report v) × R)
    (key : P ≃ (I → Pad (Positions v))) (ρ : Matrix A A ℂ) :
    let U (p : P) := (packetBankPadMatrix π (key p) ⊗ₖ (1 : Matrix R R ℂ)).submatrix E E
    (Fintype.card P : ℂ)⁻¹ • (∑ p : P, U p * ρ * (U p)ᴴ) =
      (liveReference (I → Report v) (traceExtracted (ρ.submatrix E.symm E.symm))).submatrix E E := by
  intro U
  let D (p : I → Pad (Positions v)) := packetBankPadMatrix π p ⊗ₖ (1 : Matrix R R ℂ)
  refine (padConjugationAverage_reindex E key D ρ).trans ?_
  exact congrArg (fun M : Matrix ((I → Report v) × R) ((I → Report v) × R) ℂ => M.submatrix E E)
    (packetBankPadMatrix_indexed_average π (ρ.submatrix E.symm E.symm))

/-- A trivial outside register identifies the mixed packet reference
with the normalized identity of the full carried register. -/
theorem liveReference_reindex_trace_unit {A Q : Type} [Fintype A] [DecidableEq A] [Fintype Q] [DecidableEq Q]
    (E : A ≃ Q × Unit) (ρ : Matrix A A ℂ) :
    (liveReference Q (traceExtracted (ρ.submatrix E.symm E.symm))).submatrix E E =
      ρ.trace • nativePacketUniformReference A := by
  let h := E.trans (Equiv.prodUnique Q Unit)
  have hTrace (a d : Unit) : traceExtracted (ρ.submatrix E.symm E.symm) a d = ρ.trace := by
    cases a
    cases d
    change (∑ k : Q, ρ (E.symm (k,())) (E.symm (k,()))) = ∑ k : A, ρ k k
    exact h.symm.sum_comp (fun k => ρ k k)
  ext a d
  change ((Fintype.card Q : ℂ)⁻¹ * (1 : Matrix Q Q ℂ) (E a).1 (E d).1) *
      traceExtracted (ρ.submatrix E.symm E.symm) (E a).2 (E d).2 =
    ρ.trace * ((Fintype.card A : ℂ)⁻¹ * (1 : Matrix A A ℂ) a d)
  have hCard : Fintype.card A = Fintype.card Q := Fintype.card_congr h
  rw [hTrace,hCard,Matrix.one_apply,Matrix.one_apply]
  change ((Fintype.card Q : ℂ)⁻¹ * (if h a = h d then 1 else 0)) * ρ.trace =
    ρ.trace * ((Fintype.card Q : ℂ)⁻¹ * (if a = d then 1 else 0))
  by_cases he : a = d
  · rw [if_pos (congrArg h he),if_pos he]
    exact mul_comm _ _
  · rw [if_neg (fun e => he (h.injective e)),if_neg he]
    exact mul_comm _ _

end QSampVerif
