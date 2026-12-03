import Theorems.Lem_QSampVerif_RSPInitialPad

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms
open scoped Matrix

/-- The ideal source's signed equatorial projector is exactly the density of
the retained computation state used in the subsequent MBQC preparation. -/
theorem rspEquatorProjector (choice : Fin 4) (label : Bool) :
    (1/2 : ℂ) • ((1 : Matrix Bool Bool ℂ) + (if label then (-1 : ℂ) else 1) •
      localCanonicalAxis (RSPComputationMode.equatorial.axis choice)) =
      (fun a b => equatorialState (rspEquatorPhase choice label) a * star (equatorialState (rspEquatorPhase choice label) b)) := by
  let O := localCanonicalAxis (RSPComputationMode.equatorial.axis choice)
  let sign : ℂ := if label then -1 else 1
  let s : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  let phase := eighthRoot^(rspEquatorPhase choice label).val
  have hSign : star sign = sign := by cases label <;> simp [sign]
  have hS : star s = s := by simp [s, Complex.star_def]
  have hS2 : s * s = 1/2 := by
    have hsqrt : (Real.sqrt 2 : ℂ)^2 = (2 : ℂ) := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    change (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1/2
    rw [← pow_two, inv_pow, hsqrt, one_div]
  have hUnit : phase * star phase = 1 := by
    have hn : ‖phase‖ = 1 := by simp [phase,eighthRoot_norm]
    change phase * (starRingEnd ℂ) phase = 1
    rw [Complex.mul_conj', hn]
    norm_num
  have hDiag (b : Bool) : O b b = 0 := by
    fin_cases choice <;> cases b <;>
      simp [O, RSPComputationMode.axis, localCanonicalAxis, X,Y,F,G,pauliX,pauliY,sourceAxisF,sourceAxisG]
  have hAdj : star (O true false) = O false true := by
    fin_cases choice <;>
      simp [O, RSPComputationMode.axis, localCanonicalAxis, X,Y,F,G,pauliX,pauliY,sourceAxisF,sourceAxisG,
        Complex.star_def, Complex.real_smul]
  have hLower : sign * O true false = phase := (rspEquatorPhase_axis choice label).symm
  have hUpper : sign * O false true = star phase := by
    have he := congrArg star hLower
    simpa only [star_mul,hSign,hAdj,mul_comm] using he
  ext i j
  cases i <;> cases j
  · change (1/2 : ℂ) * (1 + sign * O false false) = (s * 1) * star (s * 1)
    simp only [hDiag,mul_zero,add_zero,mul_one,hS,hS2]
  · change (1/2 : ℂ) * (0 + sign * O false true) = (s * 1) * star (s * phase)
    rw [zero_add,hUpper,mul_one,star_mul,hS,← hS2]
    ring
  · change (1/2 : ℂ) * (0 + sign * O true false) = (s * phase) * star (s * 1)
    rw [zero_add,hLower,mul_one,hS,← hS2]
    ring
  · change (1/2 : ℂ) * (1 + sign * O true true) = (s * phase) * star (s * phase)
    rw [hDiag,mul_zero,add_zero,mul_one,star_mul,hS,← hS2]
    calc
      s * s = (s * s) * (phase * star phase) := by rw [hUnit,mul_one]
      _ = (s * phase) * (star phase * s) := by ring

/-- The same statement on the conjugate orientation sector. -/
theorem rspEquatorProjector_conj (choice : Fin 4) (label : Bool) :
    ((1/2 : ℂ) • ((1 : Matrix Bool Bool ℂ) + (if label then (-1 : ℂ) else 1) •
      localCanonicalAxis (RSPComputationMode.equatorial.axis choice))).map star =
      (fun a b => star (equatorialState (rspEquatorPhase choice label) a) * equatorialState (rspEquatorPhase choice label) b) := by
  rw [rspEquatorProjector]
  ext i j
  let ψ := equatorialState (rspEquatorPhase choice label)
  change star (ψ i * star (ψ j)) = star (ψ i) * ψ j
  simp [star_mul, mul_comm]

/-- The source's signed computational projector gives exactly the labeled
basis state on the computation wire. -/
theorem rspComputationalProjector (label : Bool) :
    let ψ : Bool → ℂ := Pi.single label 1
    (1/2 : ℂ) • ((1 : Matrix Bool Bool ℂ) + (if label then (-1 : ℂ) else 1) • localCanonicalAxis Z) =
      (fun a b => ψ a * star (ψ b)) := by
  dsimp only
  rw [show localCanonicalAxis Z = pauliZ from rfl]
  ext i j
  cases label <;> cases i <;> cases j <;>
    norm_num [pauliZ,Matrix.one_apply,Pi.single_apply]

end QSampVerif.HNTest
