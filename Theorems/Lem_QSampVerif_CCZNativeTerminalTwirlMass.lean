import Theorems.Lem_QSampVerif_CCZNativeTerminalTwirl
import Theorems.Lem_QSampVerif_FactorizableInputMass
import Theorems.Lem_QSampVerif_CCZNativeAdaptivePlainBudget

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev Bank (v : ℕ) := Fin (14*3+14*6) → Report v
private abbrev LivePads (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev DeadPads (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)

/-- Tracing one factor of a product amplitude retains the other density
with the squared norm of the traced amplitude. -/
theorem traceExtracted_tensorAmplitude {A R : Type*} [Fintype A] (u : A → ℂ) (aux : R → ℂ) :
    traceExtracted (amplitudeDensity (fun p : A × R => u p.1 * aux p.2)) =
      ((nativePlainMass u : ℝ) : ℂ) • amplitudeDensity aux := by
  have hNorm (a : A) : u a * star (u a) = ((‖u a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  ext r s
  change (∑ a, (u a * aux r) * star (u a * aux s)) =
    ((∑ a, ‖u a‖ ^ 2 : ℝ) : ℂ) * (aux r * star (aux s))
  rw [Complex.ofReal_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [← hNorm,star_mul]
  ring

private theorem liveReference_realScale {A R : Type*} [Fintype A] [DecidableEq A]
    (c : ℝ) (X : Matrix R R ℂ) :
    liveReference A ((c : ℂ) • X) = (c : ℂ) • liveReference A X := by
  rw [liveReference,Matrix.kronecker_smul]
  rfl

/-- The original terminal pads convert the mass of any factorizable branch
under its outer ciphertext operator into the exact common reference mass
times the branch's live plaintext weight. -/
theorem nativeUseLayerTerminalPadMatrix_referenceMass {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref] [Fintype Out]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (u : Bank v → ℂ) (aux : Ref → ℂ)
    (G : Matrix Out (NativeUseLayerRegister v split tr (14*10) Ref) ℂ) :
    let E := nativeUseLayerTerminalFlatEquiv v split tr Ref
    let χ := (fun p : Bank v × Ref => u p.1 * aux p.2) ∘ E
    ((Fintype.card (LivePads v) : ℝ)⁻¹ * (Fintype.card (DeadPads v) : ℝ)⁻¹) *
      (∑ l : LivePads v, ∑ d : DeadPads v, let P := nativeUseLayerTerminalPadMatrix (Ref := Ref) v split tr π l d
        nativePlainMass (G *ᵥ (P *ᵥ χ))) =
      nativePlainMass u * refMass ((liveReference (Bank v) (amplitudeDensity aux)).submatrix E E) G := by
  dsimp only
  let E := nativeUseLayerTerminalFlatEquiv v split tr Ref
  let χ := (fun p : Bank v × Ref => u p.1 * aux p.2) ∘ E
  let ρ := amplitudeDensity χ
  let P := nativeUseLayerTerminalPadMatrix (Ref := Ref) v split tr π
  let a := (Fintype.card (LivePads v) : ℝ)⁻¹ * (Fintype.card (DeadPads v) : ℝ)⁻¹
  let S := (a : ℂ) • ∑ l : LivePads v, ∑ d : DeadPads v, P l d * ρ * (P l d)ᴴ
  have hTerm (l : LivePads v) (d : DeadPads v) :
      nativePlainMass (G *ᵥ (P l d *ᵥ χ)) = refMass (P l d * ρ * (P l d)ᴴ) G := by
    rw [Matrix.mulVec_mulVec]
    change (∑ b, ‖((G * P l d) *ᵥ χ) b‖ ^ 2) = _
    rw [← refMass_ket]
    simp only [refMass,ρ,amplitudeDensity,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have hAverage : S = (liveReference (Bank v) (traceExtracted (ρ.submatrix E.symm E.symm))).submatrix E E := by
    unfold S a
    simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
    exact nativeUseLayerTerminalPadMatrix_twirl v split tr π ρ
  have hPlain : ρ.submatrix E.symm E.symm = amplitudeDensity (fun p : Bank v × Ref => u p.1 * aux p.2) := by
    ext p q
    simp only [ρ,χ,amplitudeDensity,Matrix.submatrix_apply,Matrix.vecMulVec_apply,Pi.star_apply,
      Function.comp_apply,Equiv.apply_symm_apply]
  change a * (∑ l : LivePads v, ∑ d : DeadPads v, nativePlainMass (G *ᵥ (P l d *ᵥ χ))) = _
  simp only [hTerm, ← refMass_sum, ← refMass_realScale]
  change refMass S G = _
  rw [hAverage,hPlain,traceExtracted_tensorAmplitude,liveReference_realScale]
  have hScale := congrFun (congrFun (Matrix.submatrix_smul (nativePlainMass u : ℂ)
    (liveReference (Bank v) (amplitudeDensity aux))) E) E
  rw [hScale]
  change refMass ((nativePlainMass u : ℂ) • (liveReference (Bank v) (amplitudeDensity aux)).submatrix E E) G = _
  rfl

end QSampVerif.CCZInjection
