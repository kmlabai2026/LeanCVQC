import Theorems.Lem_QSampVerif_RSPInitialKeyRuntime
import Theorems.Lem_QSampVerif_HNNativeIdealSourceKraus

set_option autoImplicit false
set_option maxRecDepth 4200
set_option maxHeartbeats 200000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeLabel
open scoped Matrix Kronecker

/-- The private description computed from the first source axis and first
private answer, independently of the tags and the rest of the record. -/
def computationSiteLabel (w : Axis) (b : Bool) : RSPComputationLabel :=
  rspComputationLabel ⟨0, fun _ => w, fun _ => b⟩

theorem computationSiteLabel_record (p : RSPRetainedPreparation) :
    computationSiteLabel (p.axes 0) (p.label 0) = rspComputationLabel p := rfl

/-- At a fixed original preparation mode, the clear computation ket
is independent of the private first-axis coin and reply. -/
theorem computationSiteLabel_unpadded_axis (mode : RSPComputationMode) (choice : Fin 4) (answer : Bool) :
    (computationSiteLabel (mode.axis choice) answer).unpadded =
      (computationSiteLabel (mode.axis 0) false).unpadded := by
  cases mode
  · rfl
  · have h (c : Fin 4) (a : Bool) : computationSiteLabel (RSPComputationMode.equatorial.axis c) a =
        .equatorial (rspEquatorPhase c a) := rspComputationLabel_equatorial ⟨0, fun _ => _, fun _ => a⟩ c rfl
    rw [h,h]
    rfl

def RSPComputationLabel.conjugate : RSPComputationLabel → RSPComputationLabel
  | .computational b => .computational b
  | .equatorial u => .equatorial (-u)

theorem computationSiteLabel_conj (w : Axis) (b : Bool) :
    computationSiteLabel (sourceTagConjugation (w, b)).1 (sourceTagConjugation (w, b)).2 =
      (computationSiteLabel w b).conjugate := by
  fin_cases w <;> cases b <;> decide

private theorem star_eighthRoot_phase (u : ZMod 8) : star (eighthRoot ^ u.val) = eighthRoot ^ (-u).val := by
  have hMul : eighthRoot ^ u.val * eighthRoot ^ (-u).val = 1 := by
    rw [← eighthRoot_pow_add, add_neg_cancel, ZMod.val_zero, pow_zero]
  have hNorm : ‖eighthRoot ^ u.val‖ = 1 := by simp [norm_pow, eighthRoot_norm]
  have hStar : eighthRoot ^ u.val * star (eighthRoot ^ u.val) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hNorm, one_pow, Complex.ofReal_one]
  exact mul_left_cancel₀ (fun h => by simp [h] at hNorm) (hStar.trans hMul.symm)

theorem RSPComputationLabel.state_conjugate (u : RSPComputationLabel) :
    u.conjugate.state = star u.state := by
  cases u with
  | computational b =>
    funext x
    by_cases hx : x = b <;> simp [RSPComputationLabel.conjugate, RSPComputationLabel.state, hx]
  | equatorial u =>
    funext x
    let c := (Real.sqrt 2 : ℂ)⁻¹
    have hC : star c = c := by simp [c]
    change c * (if x then eighthRoot ^ (-u).val else 1) = star (c * if x then eighthRoot ^ u.val else 1)
    rw [star_mul, hC]
    cases x <;> simp only [Bool.false_eq_true, if_false, if_true, star_one, star_eighthRoot_phase, mul_comm]

theorem RSPComputationLabel.unpadded_conjugate (u : RSPComputationLabel) : u.conjugate.unpadded = u.unpadded := by
  cases u <;> rfl

/-- In the conjugated sector the verifier's X key is unchanged and its
phase key is negated, using the sign-reversed fresh phase coin. -/
theorem rspInitialPadKey_conjugate (u : RSPComputationLabel) (x : Bool) (t : ZMod 8) :
    rspInitialPadKey u.conjugate x (-t) = ((rspInitialPadKey u x t).1, -(rspInitialPadKey u x t).2) := by
  cases u with
  | computational b => rfl
  | equatorial u =>
    cases x <;> simp [RSPComputationLabel.conjugate, rspInitialPadKey, equatorPadExponent]

private theorem invSqrtTwo_square : ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem equatorialSite_state (choice : Fin 4) (b : Bool) :
    sourceTagState (RSPComputationMode.equatorial.axis choice, b) =
      Matrix.vecMulVec (equatorialState (rspEquatorPhase choice b))
        (star (equatorialState (rspEquatorPhase choice b))) := by
  let w := RSPComputationMode.equatorial.axis choice
  let γ := eighthRoot ^ (rspEquatorPhase choice b).val
  let h := (Real.sqrt 2 : ℂ)⁻¹
  have hγ : γ * star γ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp [γ, norm_pow, eighthRoot_norm]
  have hσ : star h = h := by simp [h]
  have h₂ : h * h = 1 / 2 := invSqrtTwo_square
  have hPhase : γ = (if b then -1 else 1) * localCanonicalAxis w true false := rspEquatorPhase_axis choice b
  have hEq (x : Bool) : equatorialState (rspEquatorPhase choice b) x = h * if x then γ else 1 := rfl
  have hAxis : localCanonicalAxis w = ![pauliX, pauliY, sourceAxisF, sourceAxisG] choice := by
    fin_cases choice <;> rfl
  have hDiag (x : Bool) : localCanonicalAxis w x x = 0 := by
    rw [hAxis]
    fin_cases choice <;> cases x <;> simp [sourceAxisF, sourceAxisG, pauliX, pauliY]
  have hAdj : star (localCanonicalAxis w true false) = localCanonicalAxis w false true := by
    rw [hAxis]
    fin_cases choice <;>
      simp [sourceAxisF, sourceAxisG, pauliX, pauliY, Complex.real_smul]
  have hPhaseAdj : star γ = (if b then -1 else 1) * localCanonicalAxis w false true := by
    rw [hPhase, star_mul, hAdj]
    cases b <;> simp
  show sourceTagState (w, b) = _
  rw [sourceTagState_formula]
  change (1 / 2 : ℂ) • (1 + (if b then (-1 : ℂ) else 1) • localCanonicalAxis w) = _
  ext x y
  cases x <;> cases y <;>
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Matrix.one_apply, Bool.false_eq_true,
      Bool.true_eq_false, if_true, if_false, Matrix.vecMulVec_apply, Pi.star_apply, hEq, mul_one,
      star_mul, hσ, hDiag, mul_zero, add_zero, zero_add]
  · exact h₂.symm
  · rw [show h * (star γ * h) = (h * h) * star γ by ring, h₂, hPhaseAdj]
  · rw [show h * γ * h = (h * h) * γ by ring, h₂, hPhase]
  · rw [show h * γ * (star γ * h) = (h * h) * (γ * star γ) by ring, h₂, hγ, mul_one]

/-- The computation qubit of the exact native source has the density matrix
of the same private preparation label used by the literal MBQC key update. -/
theorem sourceTagState_computationSiteLabel (w : Axis) (b : Bool) :
    sourceTagState (w, b) = Matrix.vecMulVec (computationSiteLabel w b).state
      (star (computationSiteLabel w b).state) := by
  by_cases hz : w = Z
  · subst w
    rw [show computationSiteLabel Z b = .computational b from
      rspComputationLabel_computational ⟨0, fun _ => Z, fun _ => b⟩ rfl]
    rw [sourceTagState_formula]
    change (1 / 2 : ℂ) • (1 + (if b then (-1 : ℂ) else 1) • pauliZ) = _
    ext x y
    cases b <;> cases x <;> cases y <;>
      norm_num [RSPComputationLabel.state, Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply, pauliZ]
  · have hw : ∃ c : Fin 4, w = RSPComputationMode.equatorial.axis c := by
      fin_cases w <;> first | contradiction | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
    obtain ⟨choice, rfl⟩ := hw
    rw [show computationSiteLabel (RSPComputationMode.equatorial.axis choice) b = .equatorial (rspEquatorPhase choice b)
      from rspComputationLabel_equatorial ⟨0, fun _ => RSPComputationMode.equatorial.axis choice, fun _ => b⟩ choice rfl]
    exact equatorialSite_state choice b

/-- The first qubit of a retained bank is the computational input. The
other eight keep their tag order under the split used by MBQC. -/
def sourceComputationSplit : Bool × Qubits 8 ≃ Qubits 9 := Fin.consEquiv (fun _ => Bool)

theorem sourceBankState_splitComputation (axes : Fin 9 → Axis) (v : Qubits 9) :
    (sourceBankState axes v).submatrix sourceComputationSplit sourceComputationSplit =
      sourceTagState (axes 0, v 0) ⊗ₖ sourceBankState (Fin.tail axes) (Fin.tail v) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [sourceComputationSplit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, sourceBankState,
    Matrix.of_apply, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]

private theorem vector_dyad_smul_unit {A : Type*} (z : ℂ) (x : A → ℂ) (hz : ‖z‖ = 1) :
    Matrix.vecMulVec (z • x) (star (z • x)) = Matrix.vecMulVec x (star x) := by
  have h : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
  ext a b
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul]
  rw [show z * x a * (star (x b) * star z) = (z * star z) * (x a * star (x b)) by ring, h, one_mul]

/-- The native label's computation qubit equals the known plaintext input
with the literal verifier X/T key applied. The statement is phase invariant. -/
theorem sourceTagState_initialPad (w : Axis) (b x : Bool) (t : ZMod 8) :
    let u := computationSiteLabel w b
    let k := rspInitialPadKey u x t
    let ψ := padXT k.1 k.2 *ᵥ u.unpadded
    sourceTagState (w, b) = Matrix.vecMulVec ψ (star ψ) := by
  let u := computationSiteLabel w b
  let k := rspInitialPadKey u x t
  obtain ⟨z, hz, h⟩ := rspInitialPadKey_state u x t
  change sourceTagState (w, b) = Matrix.vecMulVec (padXT k.1 k.2 *ᵥ u.unpadded)
    (star (padXT k.1 k.2 *ᵥ u.unpadded))
  rw [h, vector_dyad_smul_unit _ _ hz]
  exact sourceTagState_computationSiteLabel w b

theorem sourceTagState_conjugated_initialPad (w : Axis) (b x : Bool) (t : ZMod 8) :
    let u := (computationSiteLabel w b).conjugate
    let k := rspInitialPadKey u x t
    let ψ := padXT k.1 k.2 *ᵥ u.unpadded
    (sourceTagState (w, b)).map star = Matrix.vecMulVec ψ (star ψ) := by
  rw [sourceTagState_conj]
  let w' := (sourceTagConjugation (w, b)).1
  let b' := (sourceTagConjugation (w, b)).2
  have h := sourceTagState_initialPad w' b' x t
  dsimp only at h
  rw [show computationSiteLabel w' b' = (computationSiteLabel w b).conjugate from computationSiteLabel_conj w b] at h
  exact h

/-- Keep the computation qubit first, followed by the eight tags and the
original joint residual memory of the native source call. -/
def sourceComputationSplitMemory (M : Type*) : (Bool × Qubits 8) × M ≃ Qubits 9 × M :=
  sourceComputationSplit.prodCongr (Equiv.refl M)

private theorem sourceBank_kronecker_split {M : Type*} (A : Matrix (Qubits 9) (Qubits 9) ℂ) (D : Matrix M M ℂ) :
    (A ⊗ₖ D).submatrix (sourceComputationSplitMemory M) (sourceComputationSplitMemory M) =
      (A.submatrix sourceComputationSplit sourceComputationSplit) ⊗ₖ D := by
  ext x y
  rfl

/-- The private tag relabeling associated with the true conjugation flag. -/
def conjugatedBankAxes (axes : Fin 9 → Axis) (v : Qubits 9) : Fin 9 → Axis :=
  fun i => (sourceTagConjugation (axes i, v i)).1

def conjugatedBankLabel (axes : Fin 9 → Axis) (v : Qubits 9) : Qubits 9 :=
  fun i => (sourceTagConjugation (axes i, v i)).2

/-- The ideal retained branch is exactly the signed input used by the native
MBQC key schedule. Its eight tag inputs and both unnormalized memory sectors
are retained, and the two X/T pad choices are those of the corresponding labels. -/
theorem nativeIdealSourceBranch_splitPads {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (reference : Question 9) (v : Qubits 9) (ρ : Matrix (Qubits n) (Qubits n) ℂ) (x : Bool) (t : ZMod 8) :
    let memory := retainedReferenceChannel S κ L first next anchor reference ρ
    let e := sourceComputationSplitMemory (Bool × RetainedMemory n)
    let u := computationSiteLabel (axes 0) (v 0)
    let plainKey := rspInitialPadKey u x t
    let conjKey := rspInitialPadKey u.conjugate x t
    let ψ₀ := padXT plainKey.1 plainKey.2 *ᵥ u.unpadded
    let ψ₁ := padXT conjKey.1 conjKey.2 *ᵥ u.unpadded
    let T₀ := sourceBankState (Fin.tail axes) (Fin.tail v)
    let T₁ := sourceBankState (Fin.tail (conjugatedBankAxes axes v)) (Fin.tail (conjugatedBankLabel axes v))
    (nativeIdealSourceBranch S κ L first next anchor axes reference v ρ).submatrix e e =
      (1 / 512 : ℂ) •
        ((Matrix.vecMulVec ψ₀ (star ψ₀) ⊗ₖ T₀) ⊗ₖ sourceMemorySector memory false +
         (Matrix.vecMulVec ψ₁ (star ψ₁) ⊗ₖ T₁) ⊗ₖ sourceMemorySector memory true) := by
  dsimp only
  rw [nativeIdealSourceBranch_memory]
  have hConj : (sourceBankState axes v).map star =
      sourceBankState (conjugatedBankAxes axes v) (conjugatedBankLabel axes v) := sourceBankState_conj axes v
  rw [hConj]
  simp only [Matrix.submatrix_smul, Matrix.submatrix_add, Pi.smul_apply, Pi.add_apply,
    sourceBank_kronecker_split, sourceBankState_splitComputation]
  rw [sourceTagState_initialPad (axes 0) (v 0) x t]
  have hLabel : computationSiteLabel (conjugatedBankAxes axes v 0) (conjugatedBankLabel axes v 0) =
    (computationSiteLabel (axes 0) (v 0)).conjugate := computationSiteLabel_conj (axes 0) (v 0)
  rw [sourceTagState_initialPad (conjugatedBankAxes axes v 0) (conjugatedBankLabel axes v 0) x t,
    hLabel, RSPComputationLabel.unpadded_conjugate]

/-- The private computation and tag labels of the ideal call form the
actual uniform nine-bit sample, with all residual flag weights included. -/
theorem nativeIdealSourceBranch_trace_uniform {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (reference : Question 9) (v : Qubits 9) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    (nativeIdealSourceBranch S κ L first next anchor axes reference v ρ).trace = (1 / 512 : ℂ) * ρ.trace := by
  let Φ := retainedReferenceChannel S κ L first next anchor reference
  have hΦ : IsChannel Φ := retainedReferenceChannel_isChannel S κ L first next anchor reference
  have hTr := sourceMemorySector_channel_trace Φ hΦ ρ
  rw [Matrix.trace_add] at hTr
  rw [nativeIdealSourceBranch_memory, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_kronecker,
    Matrix.trace_kronecker, sourceBankState_conj, sourceBankState_trace, sourceBankState_trace, one_mul, one_mul]
  change (1 / 512 : ℂ) * ((sourceMemorySector (Φ ρ) false).trace + (sourceMemorySector (Φ ρ) true).trace) = _
  rw [hTr]

end QSampVerif.HNTest
