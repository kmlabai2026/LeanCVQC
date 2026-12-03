import Theorems.Lem_QSampVerif_PhaseTransport
import Theorems.Lem_QSampVerif_NativeMBQCMeasuredPauli

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace QSampVerif

open QAlgorithms
open scoped Matrix Classical Kronecker

noncomputable section

/-- Lift the measured equatorial character to the actual local wire with
an arbitrary entangled input and residual register. The public angle
factor acts in the ciphertext operator, while the bounded private angle
component and Pauli stay in the measured copy. -/
theorem equatorCharacter_absorbed_onCopy {R A B : Type*} [Fintype R]
    (ν γ t : ZMod 8) (x r : ZMod 2) (M : Matrix B (Bool × R) ℂ) (L : Matrix (Bool × R) A ℂ) :
    let pad := measurementPauliPad r x ⊗ₖ (1 : Matrix R R ℂ)
    let κ := equatorCharacter ν (-teleportInstruction γ x t r)
    let Q (e : Bool) := anglePauli ν e ⊗ₖ (1 : Matrix R R ℂ)
    equatorCharacter ν (equatorPadExponent x t) • (M * pad * L) =
      ∑ e : Bool, (κ • (M * Q e)) * pad * (angleComponent ν γ e • (Q e * L)) := by
  intro pad κ Q
  have hGauge (e : Bool) : Q e * pad * Q e =
      (PauliBinary.sign (equatorParity ν * r) * (if e then PauliBinary.sign x else 1)) • pad := by
    dsimp only [Q,pad]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.one_mul,
      anglePauli_gauge,Matrix.smul_kronecker]
  have hOne (e : Bool) : (κ • (M * Q e)) * pad * (angleComponent ν γ e • (Q e * L)) =
      (κ * angleComponent ν γ e * (PauliBinary.sign (equatorParity ν * r) * (if e then PauliBinary.sign x else 1))) •
        (M * pad * L) := by
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [show M * Q e * pad * (Q e * L) = M * (Q e * pad * Q e) * L by simp only [Matrix.mul_assoc],
      hGauge,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
    congr 1
    ring
  simp only [hOne,Fintype.sum_bool,if_true,Bool.false_eq_true,if_false,mul_one]
  rw [equatorCharacter_measurement,← add_smul]
  congr 1
  dsimp only [κ]
  ring

/-- Absorb both Fourier characters of a coherent source contribution
before exposing its output to a native adaptive effect. The same unknown
incoming state and all spectators are retained on both sides. -/
theorem equatorCharacter_absorbed_onCopy_cross {R A B : Type*} [Fintype R] [Fintype A] [Fintype B]
    (ν μ γ t : ZMod 8) (x r : ZMod 2) (M N : Matrix B (Bool × R) ℂ) (L K : Matrix (Bool × R) A ℂ)
    (ρ : Matrix A A ℂ) :
    let pad := measurementPauliPad r x ⊗ₖ (1 : Matrix R R ℂ)
    let P := equatorCharacter ν (equatorPadExponent x t) • (M * pad * L)
    let Q := equatorCharacter μ (equatorPadExponent x t) • (N * pad * K)
    let split (κ : ZMod 8) (outer : Matrix B (Bool × R) ℂ) (U : Matrix (Bool × R) A ℂ) (e : Bool) :=
      let S := anglePauli κ e ⊗ₖ (1 : Matrix R R ℂ)
      (equatorCharacter κ (-teleportInstruction γ x t r) • (outer * S)) * pad * (angleComponent κ γ e • (S * U))
    P * ρ * Qᴴ = ∑ e : Bool, ∑ f : Bool, split ν M L e * ρ * (split μ N K f)ᴴ := by
  intro pad P Q split
  have hP : P = ∑ e : Bool, split ν M L e := equatorCharacter_absorbed_onCopy ν γ t x r M L
  have hQ : Q = ∑ e : Bool, split μ N K e := equatorCharacter_absorbed_onCopy μ γ t x r N K
  rw [hP,hQ,Matrix.conjTranspose_sum,Matrix.sum_mul,Matrix.sum_mul]
  simp only [Matrix.mul_sum]

/-- The chronological X feedback preserves the signed equatorial
coordinate. A character on the surviving neighbor is unchanged
when its predecessor is consumed. -/
theorem teleportOutputKeyEquiv_preserves_equatorExponent (β x : ZMod 2) (t : ZMod 8) :
    let k := teleportOutputKeyEquiv β (x,t)
    equatorPadExponent k.1 k.2 = equatorPadExponent x t := by
  revert β x t
  decide

/-- The actual terminal pad-downgrade command absorbs every remaining
output character with one local Pauli insertion and one public phase,
with the tracked spectator record left intact. -/
theorem equatorCharacter_absorbed_atNativeDowngrade {A B R : Type*} [Fintype R]
    (ν t : ZMod 8) (x : ZMod 2) (M : Matrix B (Bool × R) ℂ) (L : Matrix (Bool × R) A ℂ) :
    let z := downgradePhase x t
    let pad := measurementPauliPad x z ⊗ₖ (1 : Matrix R R ℂ)
    let bare := anglePauli 0 (decide (equatorParity ν = 1))
    let Q := bare ⊗ₖ (1 : Matrix R R ℂ)
    let κ := equatorCharacter ν (-(downgradeCommand x t).val)
    equatorCharacter ν (equatorPadExponent x t) • (M * pad * L) = (κ • (M * Q)) * pad * (Q * L) := by
  intro z pad bare Q κ
  have hz : Q * pad * Q = PauliBinary.sign (equatorParity ν * z) • pad := by
    dsimp only [Q,pad]
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.one_mul]
    have hq := anglePauli_gauge 0 (decide (equatorParity ν = 1)) x z
    have hSign : PauliBinary.sign (equatorParity 0 * x) *
         (if decide (equatorParity ν = 1) then PauliBinary.sign z else 1) = PauliBinary.sign (equatorParity ν*z) := by
      obtain h|h := (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) (equatorParity ν)
      · simp [h,show equatorParity 0 = 0 by rfl]
      · simp [h,show equatorParity 0 = 0 by rfl]
    rw [hSign] at hq
    rw [show bare * measurementPauliPad x z * bare = _ from hq,Matrix.smul_kronecker]
  have hProduct : M * Q * pad * (Q * L) = M * (Q * pad * Q) * L := by simp only [Matrix.mul_assoc]
  rw [equatorCharacter_downgrade,Matrix.smul_mul,Matrix.smul_mul,hProduct,hz,Matrix.mul_smul,Matrix.smul_mul,smul_smul]

private theorem anglePauli_unitary (ν : ZMod 8) (e : Bool) :
    (anglePauli ν e)ᴴ * anglePauli ν e = (1 : Matrix Bool Bool ℂ) := by
  by_cases h : equatorParity ν = 0 <;> cases e <;>
    ext i j <;> cases i <;> cases j <;>
    simp [anglePauli,h,pauliX,pauliY,pauliZ,Matrix.mul_apply,Complex.I_mul_I]

/-- The local Fourier coefficient multiplies only a unitary Pauli copy
operation. It preserves the bound on the unnormalized local vector's
Born weight, even with earlier private records retained. -/
theorem bornWeight_anglePauli_component_le {R : Type*} [Fintype R]
    (ν γ : ZMod 8) (e : Bool) (u : Bool × R → ℂ) :
    let Q := anglePauli ν e ⊗ₖ (1 : Matrix R R ℂ)
    bornWeight (angleComponent ν γ e • (Q *ᵥ u)) ≤ bornWeight u := by
  intro Q
  have hPauli := anglePauli_unitary ν e
  have hQ : Qᴴ * Q = 1 := by
    dsimp only [Q]
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,hPauli,
      Matrix.one_mul,Matrix.one_kronecker_one]
  have hPreserve : bornWeight (Q *ᵥ u) = bornWeight u := by
    change (∑ x, ‖(Q *ᵥ u) x‖ ^ 2) = ∑ x, ‖u x‖ ^ 2
    rw [← refMass_ket,refMass,Matrix.trace_mul_cycle,hQ,Matrix.one_mul]
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.vecMulVec_apply,Pi.star_apply,Complex.re_sum,
      Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  rw [← hPreserve]
  simp only [bornWeight,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow]
  apply Finset.sum_le_sum
  intro p _
  apply mul_le_of_le_one_left (by positivity)
  nlinarith [norm_nonneg (angleComponent ν γ e),norm_angleComponent_le_one ν γ e]

/-- A computational-source key character is absorbed by a local Z on
both sides of the pad. It needs no two-term measurement split and
its spectator coordinates are unchanged. -/
theorem computationalCharacter_absorbed_onCopy {A B R : Type*} [Fintype R]
    (ν x : ZMod 2) (t : ZMod 8) (M : Matrix B (Bool × R) ℂ) (L : Matrix (Bool × R) A ℂ) :
    let pad := padXT x t ⊗ₖ (1 : Matrix R R ℂ)
    let Q := (pauliZ ^ ν.val) ⊗ₖ (1 : Matrix R R ℂ)
    PauliBinary.sign (ν * x) • (M * pad * L) = (M * Q) * pad * (Q * L) := by
  intro pad Q
  have hQ : pauliZ ^ ν.val * padXT x t * pauliZ ^ ν.val = (PauliBinary.sign (ν*x)) • padXT x t := by
    have hBit : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hBit ν with rfl|rfl
    · simp [PauliBinary.sign]
    · rcases hBit x with rfl|rfl <;> ext i j <;> cases i <;> cases j <;>
        simp [ZMod.val_one,PauliBinary.sign,padXT,pauliX,pauliZ,gateT,Matrix.diagonal_pow,Matrix.mul_apply]
  have hLift : Q * pad * Q = PauliBinary.sign (ν*x) • pad := by
    dsimp only [Q,pad]
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.one_mul,hQ,Matrix.smul_kronecker]
  rw [show M * Q * pad * (Q * L) = M * (Q * pad * Q) * L by simp only [Matrix.mul_assoc],
    hLift,Matrix.mul_smul,Matrix.smul_mul]

/-- Moving an angle character to the public ciphertext operator costs
no reference mass. It preserves the maximally mixed consumed wire and
any joint state of the remaining auxiliary registers. -/
theorem refMass_anglePauli_publicPhase {R B : Type*} [Fintype R] [Fintype B]
    (ν : ZMod 8) (e : Bool) (δ : ZMod 8) (aux : Matrix R R ℂ) (K : Matrix B (Bool × R) ℂ) :
    let Ω := ((1/2 : ℂ) • (1 : Matrix Bool Bool ℂ)) ⊗ₖ aux
    let Q := anglePauli ν e ⊗ₖ (1 : Matrix R R ℂ)
    refMass Ω (equatorCharacter ν δ • (K * Q)) = refMass Ω K := by
  intro Ω Q
  let c := equatorCharacter ν δ
  have hC : star c * c = 1 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_equatorCharacter,one_pow,Complex.ofReal_one]
  have hQu : anglePauli ν e * (anglePauli ν e)ᴴ = (1 : Matrix Bool Bool ℂ) :=
    mul_eq_one_comm.mp (anglePauli_unitary ν e)
  have hKeep : Q * Ω * Qᴴ = Ω := by
    dsimp only [Q,Ω]
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_one,hQu]
  unfold refMass
  change (((c • (K*Q)) * Ω * (c • (K*Q))ᴴ).trace).re = _
  simp only [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hC,one_smul,Matrix.conjTranspose_mul]
  rw [show K * Q * Ω * (Qᴴ * Kᴴ) = K * (Q * Ω * Qᴴ) * Kᴴ by simp only [Matrix.mul_assoc],hKeep]

end

end QSampVerif
