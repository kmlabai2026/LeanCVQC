import Theorems.Lem_QSampVerif_CCZPhysicalDirectRound
import Theorems.Lem_QSampVerif_CCZPhysicalReadAggregation
import Theorems.Lem_QSampVerif_PauliRawRecordUniform

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode PauliBinary Distillation
open scoped Matrix Classical

private theorem physicalReadPauli_apply {m : ℕ} {A B : Type*} [Fintype A]
    (R : Matrix B A ℂ) (y : Fin m → ZMod 2) (q : (Fin m → ZMod 2) × (Fin m → ZMod 2))
    (ψ : ((Fin m → ZMod 2) × A) → ℂ) (b : B) :
    (retainedDecodedPauliBranch (fun _ => R) y q *ᵥ ψ) b =
      PauliBinary.sign (q.2 ⬝ᵥ (y + q.1)) * (R *ᵥ (fun a => ψ (y + q.1,a))) b := by
  simp only [Matrix.mulVec, dotProduct, retainedDecodedPauliBranch, Matrix.of_apply,
    Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]

private theorem unitComplex_mul (a b : ℂ) (ha : a * star a = 1) (hb : b * star b = 1) :
    (a * b) * star (a * b) = 1 := by
  rw [star_mul]
  calc
    _ = (a * star a) * (b * star b) := by ring
    _ = _ := by rw [ha, hb, one_mul]

/-- A fixed Pauli term at the direct physical X/Z cut gives the original
attacked readout on both halves of the input density, followed by the same
arbitrary residual on unmeasured quantum registers. -/
theorem physicalDirectRead_decodedPauli_dyad {A B C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (v : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (P : Matrix (Report v × A) C ℂ) (p e : Pad (Positions v)) (raw : Report v)
    (R : Matrix B A ℂ) (ψ χ : C → ℂ) :
    let y := useReportWord v raw + (directWordPad v basis p).1
    let q := directWordPad v basis e
    let K := retainedDecodedPauliBranch (fun _ => R) y q * preparePhysicalDirectRead v basis π P
    let F (u : C → ℂ) := R *ᵥ basis.amplitude
      (encrypt (Equiv.refl _) e (encrypt π p (fun x a => (P *ᵥ u) (x,a)))) raw
    K * Matrix.vecMulVec ψ (star χ) * Kᴴ = Matrix.vecMulVec (F ψ) (star (F χ)) := by
  dsimp only
  let y := useReportWord v raw + (directWordPad v basis p).1
  let q := directWordPad v basis e
  let prep := preparePhysicalDirectRead v basis π P
  let K := retainedDecodedPauliBranch (fun _ => R) y q * prep
  let p₀ := (padComponents (Positions v)).symm p
  let e₀ := (padComponents (Positions v)).symm e
  let p₁ := useBasisPad v basis p₀
  let e₁ := useBasisPad v basis e₀
  let shifted := raw + e₁.1
  let index := (shifted + p₁.1) ∘ π
  let s := PauliBinary.sign (q.2 ⬝ᵥ (y + q.1))
  let a := PauliBinary.sign (if basis = .x then e₀.1 ⬝ᵥ e₀.2 else 0)
  let b := PauliBinary.sign (e₁.2 ⬝ᵥ shifted)
  let c := PauliBinary.sign (if basis = .x then p₀.1 ⬝ᵥ p₀.2 else 0)
  let d := PauliBinary.sign (p₁.2 ⬝ᵥ (shifted + p₁.1))
  let t := a * (b * (c * d))
  let G (u : C → ℂ) := basis.amplitude (fun x a => (P *ᵥ u) (x,a)) index
  let F (u : C → ℂ) := R *ᵥ basis.amplitude
    (encrypt (Equiv.refl _) e (encrypt π p (fun x a => (P *ᵥ u) (x,a)))) raw
  have hIndex : (useReportWord v).symm (y + q.1) ∘ π = index := by
    change ((useReportWord v).symm (useReportWord v (raw + p₁.1 + e₁.1))) ∘ π = _
    rw [Equiv.symm_apply_apply]
    unfold index shifted
    rw [add_right_comm]
  have hK (u : C → ℂ) (b : B) : (K *ᵥ u) b = s * (R *ᵥ G u) b := by
    unfold K
    rw [← Matrix.mulVec_mulVec, physicalReadPauli_apply]
    have h (a : A) : (prep *ᵥ u) (y + q.1,a) = G u a := by
      unfold prep G
      rw [preparePhysicalDirectRead_apply, hIndex]
    rw [funext h]
  have hF (u : C → ℂ) (w : A) :
      basis.amplitude (encrypt (Equiv.refl _) e (encrypt π p (fun x a => (P *ᵥ u) (x,a)))) raw w =
        t * G u w := by
    have hOuter := useBasisPad_amplitude v basis (Equiv.refl _) e₀
      (encrypt π p (fun x a => (P *ᵥ u) (x,a))) raw w
    rw [show padComponents (Positions v) e₀ = e from Equiv.apply_symm_apply _ _] at hOuter
    change _ = a * (b * basis.amplitude (encrypt π p (fun x a => (P *ᵥ u) (x,a))) shifted w) at hOuter
    have hInner := useBasisPad_amplitude v basis π p₀ (fun x a => (P *ᵥ u) (x,a)) shifted w
    rw [show padComponents (Positions v) p₀ = p from Equiv.apply_symm_apply _ _] at hInner
    change _ = c * (d * G u w) at hInner
    rw [hOuter, hInner]
    unfold t
    simp only [mul_assoc]
  have hFR (u : C → ℂ) (w : B) : F u w = t * (R *ᵥ G u) w := by
    unfold F
    rw [show basis.amplitude (encrypt (Equiv.refl _) e (encrypt π p (fun x a => (P *ᵥ u) (x,a)))) raw =
      t • G u from funext (hF u), Matrix.mulVec_smul]
    rfl
  have hs : s * star s = 1 := bellPhase_unit _
  have ht : t * star t = 1 := unitComplex_mul a _ (bellPhase_unit _) <|
    unitComplex_mul b _ (bellPhase_unit _) <| unitComplex_mul c d (bellPhase_unit _) (bellPhase_unit _)
  change K * Matrix.vecMulVec ψ (star χ) * Kᴴ = Matrix.vecMulVec (F ψ) (star (F χ))
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  ext u w
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, hK, hFR, star_mul]
  simp only [show ∀ a b c : ℂ, a * b * (star c * star a) = (a * star a) * (b * star c) by
    intros; ring, hs, ht, one_mul]

private abbrev DirectWord (v : ℕ) := Fin (3 * 7 ^ v) → ZMod 2

/-- The directly measured Pauli coordinates are a bijection, for both the
original packet pad and every physical fault on the same packet. -/
def directWordPadEquiv (v : ℕ) (basis : MeasurementBasis) :
    Pad (Positions v) ≃ DirectWord v × DirectWord v :=
  (padComponents (Positions v)).symm.trans ((useBasisPad v basis).trans
    ((useReportWord v).prodCongr (useReportWord v)))

private noncomputable instance (v : ℕ) : Fintype (Pad (Positions v)) :=
  Fintype.ofEquiv _ (padComponents (Positions v))

/-- Exact measured Fourier expansion of an atomic X/Z cut with the literal
strict decoder, the original raw report, and an arbitrary ciphertext operator. -/
theorem physicalDirectUseRound_twirl_attackedDyads {A B C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (v : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (P : Matrix (Report v × A) C ℂ)
    (M : Matrix (DirectWord v × B) (DirectWord v × A) ℂ)
    (raw : Report v) (decoded : Bool) (ψ χ : C → ℂ) :
    let a := physicalDirectUseRound v basis π P M raw decoded
    (∑ p : Pad (Positions v), if basis.decode v π p raw = some decoded then
      ∑ e : Pad (Positions v),
        let R := retainedPauliResidual a.attack (directWordPad v basis e) a.raw
        let F (u : C → ℂ) := R *ᵥ basis.amplitude
          (encrypt (Equiv.refl _) e (encrypt π p (fun x a => (P *ᵥ u) (x,a)))) raw
        Matrix.vecMulVec (F ψ) (star (F χ))
      else 0) = (Fintype.card (DirectWord v) : ℂ) •
        acceptingTwirlRound a.prepare a.attack a.accept a.raw (Matrix.vecMulVec ψ (star χ)) := by
  dsimp only
  let a := physicalDirectUseRound v basis π P M raw decoded
  let E := directWordPadEquiv v basis
  let ρ := Matrix.vecMulVec ψ (star χ)
  let G (p e : Pad (Positions v)) :=
    let R := retainedPauliResidual a.attack (E e) a.raw
    let F (u : C → ℂ) := R *ᵥ basis.amplitude
      (encrypt (Equiv.refl _) e (encrypt π p (fun x a => (P *ᵥ u) (x,a)))) raw
    Matrix.vecMulVec (F ψ) (star (F χ))
  exact acceptingTwirlRound_replayOriginalFaults E E a a.raw
    (fun p => basis.decode v π p raw = some decoded) ρ G
    (fun p => (physicalDirectUseRound_accept v basis π P M raw decoded p).symm)
    (fun p e => (physicalDirectRead_decodedPauli_dyad v basis π P p e raw
      (retainedPauliResidual a.attack (E e) a.raw) ψ χ).symm)

/-- A fixed low-weight atomic history removes to the exact decoded X/Z
logical read or rejection while retaining an arbitrary outside residual. -/
theorem physicalDirectHistory_lowWeight_sum {A B : Type*} [Fintype A]
    (v : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (e : Pad (Positions v)) (raw : Report v) (decoded : Bool)
    (R : Matrix B A ℂ) (η ξ : Bool → A → ℂ) (he : (basis.flipSupport e).card < 3 ^ v) :
    (∑ p : Pad (Positions v), if basis.decode v π p raw = some decoded then
      let F (u : Bool → A → ℂ) := R *ᵥ basis.amplitude
        (encrypt (Equiv.refl _) e (encrypt π p (encodeWithTraps v u))) raw
      Matrix.vecMulVec (F η) (star (F ξ))
      else 0) =
      if basis.undetectedFlip v π e then
        (Fintype.card (DirectWord v) : ℂ) •
          Matrix.vecMulVec (R *ᵥ basis.logicalRead η decoded) (star (R *ᵥ basis.logicalRead ξ decoded))
      else 0 := by
  let E := padComponents (Positions v)
  let d : ℂ := Fintype.card (DirectWord v)
  have hReport : (Fintype.card (Report v) : ℂ) = d := by
    rw [Fintype.card_congr (useReportWord v)]
  have hPad : (Fintype.card (Report v × Report v) : ℂ) = d * d := by
    rw [Fintype.card_prod, Nat.cast_mul, hReport]
  have hd : d ≠ 0 := by
    change (Fintype.card (DirectWord v) : ℂ) ≠ 0
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let F (u : Bool → A → ℂ) (p : Pad (Positions v)) := basis.amplitude
    (encrypt (Equiv.refl _) e (encrypt π p (encodeWithTraps v u))) raw
  let G (p : Pad (Positions v)) : Matrix A A ℂ :=
    if basis.decode v π p raw = some decoded then Matrix.vecMulVec (F η p) (star (F ξ p)) else 0
  have hG : (∑ p, G p) = if basis.undetectedFlip v π e then
      d • Matrix.vecMulVec (basis.logicalRead η decoded) (star (basis.logicalRead ξ decoded)) else 0 := by
    rw [← Equiv.sum_comp E G]
    let J (u : Bool) (r : A × Bool) := if r.2 then ξ u r.1 else η u r.1
    ext x y
    rw [Matrix.sum_apply]
    have hTerm (p : Pad (Positions v)) : G p x y = basis.decodedDensity v π p
        (encrypt (Equiv.refl _) e (encrypt π p (encodeWithTraps v J))) raw decoded (x,false) (y,true) := by
      unfold G MeasurementBasis.decodedDensity
      split
      · change F η p x * star (F ξ p y) = _
        cases basis <;> rfl
      · rfl
    simp only [hTerm]
    have hLow := basis.rawDensity_lowWeight_uniform v π e J raw decoded (x,false) (y,true) he
    by_cases hPass : basis.undetectedFlip v π e
    · rw [if_pos hPass, hPad, hReport] at hLow
      rw [if_pos hPass]
      have h := congrArg ((d*d) * ·) hLow
      rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hd hd), one_mul,
        show d * d * (d⁻¹ * (basis.logicalRead J decoded (x,false) *
          star (basis.logicalRead J decoded (y,true)))) =
            d * (basis.logicalRead J decoded (x,false) * star (basis.logicalRead J decoded (y,true))) by
          rw [mul_assoc d d, ← mul_assoc d d⁻¹, mul_inv_cancel₀ hd, one_mul]] at h
      cases basis <;> exact h
    · rw [if_neg hPass, hPad] at hLow
      rw [if_neg hPass, Matrix.zero_apply]
      have h := congrArg ((d*d) * ·) hLow
      rwa [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hd hd), one_mul, mul_zero] at h
  change (∑ p : Pad (Positions v), if basis.decode v π p raw = some decoded then
      Matrix.vecMulVec (R *ᵥ F η p) (star (R *ᵥ F ξ p)) else 0) = _
  have hPull : (∑ p : Pad (Positions v), if basis.decode v π p raw = some decoded then
      Matrix.vecMulVec (R *ᵥ F η p) (star (R *ᵥ F ξ p)) else 0) = R * (∑ p, G p) * Rᴴ := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    unfold G
    split
    · rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
    · simp only [Matrix.mul_zero, Matrix.zero_mul]
  rw [hPull, hG]
  split
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  · simp only [Matrix.mul_zero, Matrix.zero_mul]

end QSampVerif.CCZInjection
