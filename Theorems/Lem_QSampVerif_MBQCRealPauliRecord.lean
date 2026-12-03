import Theorems.Lem_QSampVerif_MBQCTrapPauliRecords

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker

noncomputable section

/-- The real local teleported branch with the isolated measured-register
Pauli, followed by the original decoded-outcome X correction. -/
def realTeleportPauliRecord (γ : ZMod 8) (flip sign : Bool) (ψ : Bool → ℂ) : Bool × Bool → ℂ :=
  let before := (((hadamard * gateT ^ γ.val) ⊗ₖ (1 : Matrix Bool Bool ℂ)) * controlled pauliZ) *ᵥ
    (fun p : Bool × Bool => ψ p.1 * equatorialState 0 p.2)
  let measured := (TrapCopy.measuredTrapPauli flip sign ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ before
  fun p => measured (p.1,xor p.2 p.1)

/-- The measured X component gives the surviving plaintext X fault. The Z
component is entirely a scalar on the decoded record and is retained in
cross terms. -/
theorem realTeleportPauliRecord_factor (γ : ZMod 8) (flip sign : Bool) (ψ : Bool → ℂ) (d b : Bool) :
    realTeleportPauliRecord γ flip sign ψ (d,b) =
      ((if sign && xor d flip then (-1 : ℂ) else 1) * (Real.sqrt 2 : ℂ)⁻¹) *
        ((pauliX ^ flip.toNat * (hadamard * gateT ^ γ.val)) *ᵥ ψ) b := by
  unfold realTeleportPauliRecord
  rw [TrapCopy.measuredTrapPauli_mulVec, teleport_before_measurement]
  let U := hadamard * gateT ^ γ.val
  let w := U *ᵥ ψ
  have hX (b : Bool) : ((pauliX * U) *ᵥ ψ) b = w (!b) := by
    rw [← Matrix.mulVec_mulVec]
    cases b <;> simp [w, Matrix.mulVec, dotProduct, pauliX]
  change (if sign && xor d flip then (-1 : ℂ) else 1) *
      ((Real.sqrt 2 : ℂ)⁻¹ * ((pauliX ^ (xor d flip).toNat * U) *ᵥ ψ) (xor b d)) = _
  cases flip <;> cases d <;> cases b <;>
    simp [U, w, hX]

/-- Through arbitrary entangled spectator fibers the benign measured
Pauli leaves exactly the intended logical gate and a common private-record
scalar. -/
theorem realTeleportPauliRecord_noFlip_with_reference {R : Type*}
    (γ : ZMod 8) (sign : Bool) (ψ : Bool × R → ℂ) (d b : Bool) (r : R) :
    realTeleportPauliRecord γ false sign (fun u => ψ (u,r)) (d,b) =
      ((if sign && d then (-1 : ℂ) else 1) * (Real.sqrt 2 : ℂ)⁻¹) *
        ((hadamard * gateT ^ γ.val) *ᵥ fun u => ψ (u,r)) b := by
  simpa using realTeleportPauliRecord_factor γ false sign (fun u => ψ (u,r)) d b

/-- For a common measured Pauli, forgetting the private decoded result
leaves the exact coherent logical gate with its isolated X fault. The
input vectors on both sides may be independently entangled with the
remaining live register. -/
theorem realTeleportPauliRecord_cross_marginal {R : Type*}
    (γ : ZMod 8) (flip sign : Bool) (ψ φ : Bool × R → ℂ) :
    let L (a : Bool × R) := ((pauliX ^ flip.toNat * (hadamard * gateT ^ γ.val)) *ᵥ fun b => ψ (b,a.2)) a.1
    let K (a : Bool × R) := ((pauliX ^ flip.toNat * (hadamard * gateT ^ γ.val)) *ᵥ fun b => φ (b,a.2)) a.1
    let u (p : Bool × (Bool × R)) := realTeleportPauliRecord γ flip sign (fun b => ψ (b,p.2.2)) (p.1,p.2.1)
    let v (p : Bool × (Bool × R)) := realTeleportPauliRecord γ flip sign (fun b => φ (b,p.2.2)) (p.1,p.2.1)
    traceExtracted (Matrix.vecMulVec u (star v)) = Matrix.vecMulVec L (star K) := by
  intro L K u v
  let scale (d : Bool) : ℂ := (if sign && xor d flip then (-1 : ℂ) else 1) * (Real.sqrt 2 : ℂ)⁻¹
  have hU (d : Bool) (p : Bool × R) : u (d,p) = scale d * L p := realTeleportPauliRecord_factor _ _ _ _ _ _
  have hV (d : Bool) (p : Bool × R) : v (d,p) = scale d * K p := realTeleportPauliRecord_factor _ _ _ _ _ _
  have hHalf (d : Bool) : scale d * star (scale d) = (2 : ℂ)⁻¹ := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    have hs : ‖scale d‖ = (Real.sqrt 2)⁻¹ := by
      simp only [scale,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
      split_ifs <;> simp
    rw [hs,inv_pow,Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num
  ext a b
  simp only [traceExtracted,Matrix.of_apply,Matrix.vecMulVec_apply,Pi.star_apply,hU,hV,star_mul]
  have hTerm (d : Bool) : scale d * L a * (star (K b) * star (scale d)) = (2 : ℂ)⁻¹ * (L a * star (K b)) := by
    rw [← hHalf d]
    ring
  simp only [hTerm,Fintype.sum_bool]
  ring

/-- Read one decoded outcome in a live real-copy row, retaining the other
rows as arbitrary quantum spectators. -/
def realPauliRowResponse {rows : ℕ} (γ : ZMod 8) (flip sign decoded : Bool)
    (r : Fin rows) (ψ : QState rows) : QState rows :=
  fun x => realTeleportPauliRecord γ flip sign (fun b => ψ (Function.update x r b)) (decoded,x r)

/-- The decoded real-copy branch scalar has modulus `1/√2`, independently
of the state and of the chosen Pauli. -/
def realPauliRowScalar (flip sign decoded : Bool) : ℂ :=
  (if sign && xor decoded flip then (-1 : ℂ) else 1) * (Real.sqrt 2 : ℂ)⁻¹

theorem norm_realPauliRowScalar_sq (flip sign decoded : Bool) : ‖realPauliRowScalar flip sign decoded‖ ^ 2 = 1/2 := by
  have h : ‖realPauliRowScalar flip sign decoded‖ = (Real.sqrt 2)⁻¹ := by
    simp only [realPauliRowScalar,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    split_ifs <;> simp
  rw [h,inv_pow,Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)),one_div]

theorem realPauliRowResponse_factor {rows : ℕ} (γ : ZMod 8) (flip sign decoded : Bool)
    (r : Fin rows) (ψ : QState rows) :
    realPauliRowResponse γ flip sign decoded r ψ = realPauliRowScalar flip sign decoded •
      apply1 (pauliX ^ flip.toNat * (hadamard * gateT ^ γ.val)) r ψ := by
  funext x
  exact realTeleportPauliRecord_factor γ flip sign (fun b => ψ (Function.update x r b)) decoded (x r)

private theorem realPauliRowResponse_scale {rows : ℕ} (γ : ZMod 8) (flip sign decoded : Bool)
    (r : Fin rows) (c : ℂ) (ψ : QState rows) :
    realPauliRowResponse γ flip sign decoded r (c • ψ) = c • realPauliRowResponse γ flip sign decoded r ψ := by
  rw [realPauliRowResponse_factor,realPauliRowResponse_factor]
  funext x
  simp only [apply1,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- All measured rows in their native chronological order produce one
common record scalar and carry the corresponding local corrected gates
on the live real-copy register. -/
theorem realPauliHorizontalSweep_factor {rows : ℕ} (rs : List (Fin rows)) (γ : Fin rows → ZMod 8)
    (flip sign decoded : Fin rows → Bool) (ψ : QState rows) :
    rs.foldl (fun u r => realPauliRowResponse (γ r) (flip r) (sign r) (decoded r) r u) ψ =
      (rs.map (fun r => realPauliRowScalar (flip r) (sign r) (decoded r))).prod •
        rs.foldl (fun u r => apply1 (pauliX ^ (flip r).toNat * (hadamard * gateT ^ (γ r).val)) r u) ψ := by
  have hScale (xs : List (Fin rows)) (c : ℂ) (u : QState rows) :
      xs.foldl (fun u r => realPauliRowResponse (γ r) (flip r) (sign r) (decoded r) r u) (c • u) =
        c • xs.foldl (fun u r => realPauliRowResponse (γ r) (flip r) (sign r) (decoded r) r u) u := by
    induction xs generalizing u with
    | nil => rfl
    | cons r xs ih => simp only [List.foldl_cons,realPauliRowResponse_scale,ih]
  induction rs generalizing ψ with
  | nil => simp
  | cons r rs ih =>
    simp only [List.foldl_cons,List.map_cons,List.prod_cons,realPauliRowResponse_factor (γ r) (flip r) (sign r) (decoded r) r ψ]
    rw [hScale,ih,smul_smul]

end

end QSampVerif
