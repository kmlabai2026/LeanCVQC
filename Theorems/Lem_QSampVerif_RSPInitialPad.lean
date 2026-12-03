import Theorems.Lem_QSampVerif_HNExtractionChart
import Theorems.Lem_QSampVerif_RSPAttemptReplay
import Theorems.Lem_QSampVerif_PadDowngrade

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms
open scoped Matrix

/-- The base phase exponents of the source's equatorial axes X, Y, F, G. -/
def rspEquatorBase (choice : Fin 4) : ZMod 8 := ![0,2,3,1] choice

def rspEquatorPhase (choice : Fin 4) (label : Bool) : ZMod 8 :=
  rspEquatorBase choice + if label then 4 else 0

/-- The four fair equatorial choices and a fair outcome give the eight
MBQC preparation labels in exactly the original order of axes. -/
noncomputable def rspEquatorPhaseEquiv : Fin 4 × Bool ≃ ZMod 8 :=
  Equiv.ofBijective (fun z => rspEquatorPhase z.1 z.2) (by decide)

inductive RSPComputationLabel
  | computational (label : Bool)
  | equatorial (exponent : ZMod 8)
  deriving DecidableEq

/-- The private description of the one computation qubit in a retained bank. -/
def rspComputationLabel (p : RSPRetainedPreparation) : RSPComputationLabel :=
  let w := p.axes 0
  let lab := p.label 0
  if w = Z then .computational lab else
    let phase : ZMod 8 := ![0,2,0,3,1] w
    .equatorial (phase + if lab then 4 else 0)

theorem rspComputationLabel_computational (p : RSPRetainedPreparation) (h : p.axes 0 = Z) :
    rspComputationLabel p = .computational (p.label 0) := by
  simp only [rspComputationLabel, h, if_true]

theorem rspComputationLabel_equatorial (p : RSPRetainedPreparation) (choice : Fin 4)
    (h : p.axes 0 = RSPComputationMode.equatorial.axis choice) :
    rspComputationLabel p = .equatorial (rspEquatorPhase choice (p.label 0)) := by
  unfold rspComputationLabel
  simp only [h]
  fin_cases choice <;> rfl

private theorem eighthRoot_cartesian : eighthRoot = ((Real.sqrt 2 : ℂ)⁻¹) * (1 + Complex.I) := by
  have hS : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hInv : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hExponent : Complex.I * (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  unfold eighthRoot
  rw [hExponent, Complex.exp_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four, hInv]
  push_cast
  ring

private theorem rspEquatorBase_axis (choice : Fin 4) :
    eighthRoot^(rspEquatorBase choice).val = localCanonicalAxis (RSPComputationMode.equatorial.axis choice) true false := by
  fin_cases choice
  · change eighthRoot^0 = pauliX true false
    simp [pauliX]
  · change eighthRoot^2 = pauliY true false
    rw [eighthRoot_sq]
    rfl
  · change eighthRoot^3 = sourceAxisF true false
    rw [show (3 : ℕ) = 2+1 by decide, pow_succ, eighthRoot_sq, eighthRoot_cartesian]
    simp [sourceAxisF, pauliX, pauliY, Complex.real_smul]
    ring_nf
    rw [Complex.I_sq]
    ring
  · change eighthRoot^1 = sourceAxisG true false
    rw [pow_one, eighthRoot_cartesian]
    simp [sourceAxisG, pauliX, pauliY, Complex.real_smul]
    ring_nf

/-- The literal equatorial label gives the lower amplitude phase of the
requested signed eigenstate. -/
theorem rspEquatorPhase_axis (choice : Fin 4) (label : Bool) :
    eighthRoot^(rspEquatorPhase choice label).val =
      (if label then (-1 : ℂ) else 1) * localCanonicalAxis (RSPComputationMode.equatorial.axis choice) true false := by
  cases label
  · have he : rspEquatorPhase choice false = rspEquatorBase choice := by simp [rspEquatorPhase]
    rw [he]
    simpa only [Bool.false_eq_true, if_false, one_mul] using rspEquatorBase_axis choice
  · change eighthRoot ^ (rspEquatorBase choice + 4).val = (-1 : ℂ) * _
    rw [eighthRoot_pow_add, rspEquatorBase_axis]
    change _ * eighthRoot^4 = _
    rw [eighthRoot_four]
    simp

/-- A uniformly sampled label, followed by one fresh X coin, is identified
bijectively with the original uniform MBQC X/T pad pair. -/
noncomputable def rspEquatorPadEquiv : (Fin 4 × Bool) × ZMod 2 ≃ ZMod 2 × ZMod 8 :=
  (Equiv.prodComm _ _).trans ((Equiv.prodCongr (Equiv.refl _) rspEquatorPhaseEquiv).trans equatorPadKeyEquiv)

theorem rspEquatorPad_apply (choice : Fin 4) (label : Bool) (x : ZMod 2) :
    rspEquatorPadEquiv ((choice,label),x) = (x,equatorPadExponent x (rspEquatorPhase choice label)) := rfl

theorem rspEquatorPad_state (choice : Fin 4) (label : Bool) (x : ZMod 2) :
    let pad := rspEquatorPadEquiv ((choice,label),x)
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      padXT pad.1 pad.2 *ᵥ equatorialState 0 = ω • equatorialState (rspEquatorPhase choice label) := by
  exact padXT_apply_equator x (rspEquatorPhase choice label)

/-- A computational source label determines the X pad. Every fresh T key
produces the identical computational-basis input. -/
theorem rspComputationalPad_state (label : Bool) (t : ZMod 8) :
    padXT (label.toNat : ZMod 2) t *ᵥ (Pi.single false (1 : ℂ)) = Pi.single label 1 := by
  cases label
  · have h : decide ((0 : ZMod 2) = 1) = false := by decide
    simpa only [Bool.toNat_false, Nat.cast_zero, h] using padXT_apply_basis_zero (0 : ZMod 2) t
  · simpa only [Bool.toNat_true, Nat.cast_one, decide_true] using padXT_apply_basis_zero (1 : ZMod 2) t

end QSampVerif.HNTest
