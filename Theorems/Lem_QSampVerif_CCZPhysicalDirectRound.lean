import Theorems.Lem_QSampVerif_CCZPhysicalGadgetMatrices
import Theorems.Lem_QSampVerif_CCZUseChronologicalPads

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open TrapCode PauliBinary Distillation
open scoped Matrix Kronecker Classical

private abbrev UseWord (v : ℕ) := Fin (3 * 7 ^ v) → ZMod 2

/-- Rotation from the prescribed basis to the computational-basis measurement. -/
noncomputable def physicalPacketBasisMatrix (v : ℕ) (basis : MeasurementBasis) :
    Matrix (Report v) (Report v) ℂ :=
  match basis with
  | .z => 1
  | .x => Matrix.of fun a b => plusTrapScale (Positions v) * PauliBinary.sign (a ⬝ᵥ b)

theorem physicalPacketBasisMatrix_apply {Ref : Type*} (v : ℕ) (basis : MeasurementBasis)
    (φ : Report v → Ref → ℂ) (raw : Report v) (r : Ref) :
    (physicalPacketBasisMatrix v basis *ᵥ (φ · r)) raw = basis.amplitude φ raw r := by
  cases basis
  · simp only [MeasurementBasis.amplitude, physicalPacketBasisMatrix, Matrix.one_mulVec]
  · simp only [MeasurementBasis.amplitude, physicalPacketBasisMatrix, Matrix.mulVec, Matrix.of_apply, dotProduct,
      TrapCode.fourier, Finset.mul_sum, mul_assoc]

/-- The prescribed physical X/Z readout basis is a unitary change of the
packet coordinates, before its original report is selected. -/
theorem physicalPacketBasisMatrix_unitary (v : ℕ) (basis : MeasurementBasis) :
    (physicalPacketBasisMatrix v basis)ᴴ * physicalPacketBasisMatrix v basis = 1 ∧
      physicalPacketBasisMatrix v basis * (physicalPacketBasisMatrix v basis)ᴴ = 1 := by
  have h : (physicalPacketBasisMatrix v basis)ᴴ * physicalPacketBasisMatrix v basis = 1 := by
    cases basis with
    | z => simp [physicalPacketBasisMatrix]
    | x => exact physicalFourierMatrix_isometry
  exact ⟨h, mul_eq_one_comm.mp h⟩

/-- Move the packet's physical basis choice and its trap permutation into the
prepare map of the computational-word twirl. The remaining quantum register
is kept explicitly in the second matrix coordinate. -/
noncomputable def preparePhysicalDirectRead {A C : Type*} [Fintype A] [DecidableEq A]
    (v : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (P : Matrix (Report v × A) C ℂ) : Matrix (UseWord v × A) C ℂ :=
  ((physicalPacketBasisMatrix v basis ⊗ₖ (1 : Matrix A A ℂ)) * P).submatrix
    (fun x => ((useReportWord v).symm x.1 ∘ π,x.2)) id

theorem preparePhysicalDirectRead_apply {A C : Type*} [Fintype A] [DecidableEq A] [Fintype C]
    (v : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (P : Matrix (Report v × A) C ℂ) (ψ : C → ℂ) (raw : UseWord v) (a : A) :
    (preparePhysicalDirectRead v basis π P *ᵥ ψ) (raw,a) =
      basis.amplitude (fun x b => (P *ᵥ ψ) (x,b)) ((useReportWord v).symm raw ∘ π) a := by
  let ψ' : Report v → A × Unit → ℂ := fun w x => (P *ᵥ ψ) (w,x.1)
  let w := (useReportWord v).symm raw ∘ π
  let K := physicalPacketBasisMatrix v basis ⊗ₖ (1 : Matrix A A ℂ)
  change ((K * P) *ᵥ ψ) (w,a) = _
  rw [← Matrix.mulVec_mulVec]
  exact (mulVec_tensoredIdentity (physicalPacketBasisMatrix v basis) ψ' w a ()).trans
    (physicalPacketBasisMatrix_apply v basis (fun x b => (P *ᵥ ψ) (x,b)) w a)

/-- Write a directly measured pad in the computed basis and physical word layout. -/
def directWordPad (v : ℕ) (basis : MeasurementBasis) (p : Pad (Positions v)) :
    UseTwirlWordPad v :=
  ((useReportWord v).prodCongr (useReportWord v)) (useBasisPad v basis ((padComponents (Positions v)).symm p))

/-- Exact native X/Z measurement subroutine with its raw word recorded at the
physical output, its stringent decoded-bit check, and an arbitrary ciphertext
operation in the rotated physical basis. -/
noncomputable def physicalDirectUseRound {A B C : Type*} [Fintype A] [DecidableEq A]
    (v : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (P : Matrix (Report v × A) C ℂ)
    (M : Matrix (UseWord v × B) (UseWord v × A) ℂ)
    (raw : Report v) (decoded : Bool) : UseFreshRound C A B (UseWord v) (3 * 7 ^ v) where
  prepare := preparePhysicalDirectRead v basis π P
  attack := keepMeasuredWord M
  accept := fun _ => strictUseMeasurementWords basis v π decoded
  raw := useReportWord v raw

/-- The decoded condition of the matrix subroutine is exactly the original
verifier's check against the physical pad and its retained raw record. -/
theorem physicalDirectUseRound_accept {A B C : Type*} [Fintype A] [DecidableEq A]
    (v : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (P : Matrix (Report v × A) C ℂ) (M : Matrix (UseWord v × B) (UseWord v × A) ℂ)
    (raw : Report v) (decoded : Bool) (p : Pad (Positions v)) :
    let a := physicalDirectUseRound v basis π P M raw decoded
    a.raw + (directWordPad v basis p).1 ∈ a.accept a.raw ↔
      basis.decode v π p raw = some decoded := by
  have hp : (directWordPad v basis p).1 = useReportWord v (basis.flipMask p) := by
    change useReportWord v
      ((useBasisPad v basis ((padComponents (Positions v)).symm p)).1) = _
    rw [useBasisPad_flip, Equiv.apply_symm_apply]
  dsimp only [physicalDirectUseRound]
  rw [hp]
  exact strictUseMeasurementWords_iff basis v π p raw decoded

/-- The direct native measurement matrix has the expected contraction when the
rotated attack is identity. The scalar is the phase from the oriented pad. -/
theorem physicalDirectUseRound_identity_amplitude {A C : Type*} [Fintype A] [DecidableEq A] [Fintype C]
    (v : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v)) (P : Matrix (Report v × A) C ℂ)
    (raw : Report v) (decoded : Bool) (p : Pad (Positions v)) (ψ : C → ℂ) (b : A) :
    let a := physicalDirectUseRound v basis π P (1 : Matrix (UseWord v × A) (UseWord v × A) ℂ) raw decoded
    let k := directWordPad v basis p
    let y := a.raw + k.1
    ((retainedPaddedBranch (1 : Matrix (UseWord v × A) (UseWord v × A) ℂ) y k * a.prepare) *ᵥ ψ) b =
      PauliBinary.sign (k.2 ⬝ᵥ y) *
        basis.amplitude (fun x s => (P *ᵥ ψ) (x,s)) ((useReportWord v).symm y ∘ π) b := by
  dsimp only
  let k := directWordPad v basis p
  let y := useReportWord v raw + k.1
  let Q := preparePhysicalDirectRead v basis π P
  change ((retainedPaddedBranch (1 : Matrix (UseWord v × A) (UseWord v × A) ℂ) y k * Q) *ᵥ ψ) b =
    PauliBinary.sign (k.2 ⬝ᵥ y) * _
  rw [← Matrix.mulVec_mulVec]
  have h (x : UseWord v × A) : (y + k.1,b) = (x.1 + k.1,x.2) ↔ (y,b) = x := by
    simp only [Prod.ext_iff, add_right_cancel_iff]
  simp only [Matrix.mulVec, dotProduct, retainedPaddedBranch, Matrix.of_apply, Matrix.one_apply, h,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 1
  exact preparePhysicalDirectRead_apply v basis π P ψ y b

private theorem phase_unit' (x : ZMod 2) :
    PauliBinary.sign x * star (PauliBinary.sign x) = 1 := by
  have h : x = 0 ∨ x = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) x
  rcases h with rfl | rfl <;> simp

/-- For identity ciphertext action, the physical X/Z round's actual report and
acceptance branch give the same complete density as measuring the encrypted
packet directly. Two independent input amplitudes retain all coherences. -/
theorem physicalDirectUseRound_identity_dyad {A C : Type*} [Fintype A] [DecidableEq A] [Fintype C]
    (v : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (P : Matrix (Report v × A) C ℂ) (raw : Report v) (decoded : Bool)
    (p : Pad (Positions v)) (ψ χ : C → ℂ) :
    let a := physicalDirectUseRound v basis π P (1 : Matrix (UseWord v × A) (UseWord v × A) ℂ) raw decoded
    acceptingPhysicalRoundAt a.prepare a.attack a.accept a.raw (directWordPad v basis p)
      (Matrix.vecMulVec ψ (star χ)) =
      if basis.decode v π p raw = some decoded then
        let f (u : C → ℂ) (b : A) := basis.amplitude
          (encrypt π p (fun x s => (P *ᵥ u) (x,s))) raw b
        Matrix.vecMulVec (f ψ) (star (f χ))
      else 0 := by
  dsimp only
  let k := directWordPad v basis p
  let y := useReportWord v raw + k.1
  let a := physicalDirectUseRound v basis π P (1 : Matrix (UseWord v × A) (UseWord v × A) ℂ) raw decoded
  let F (u : C → ℂ) (b : A) := basis.amplitude (encrypt π p (fun x s => (P *ᵥ u) (x,s))) raw b
  have ha : useReportWord v raw + k.1 ∈ a.accept (useReportWord v raw) ↔
      basis.decode v π p raw = some decoded :=
    physicalDirectUseRound_accept v basis π P _ raw decoded p
  change acceptingPhysicalRoundAt a.prepare (keepMeasuredWord (1 : Matrix (UseWord v × A)
      (UseWord v × A) ℂ)) a.accept (useReportWord v raw) k (Matrix.vecMulVec ψ (star χ)) =
    if basis.decode v π p raw = some decoded then Matrix.vecMulVec (F ψ) (star (F χ)) else 0
  rw [acceptingPhysicalRoundAt_keepMeasuredWord]
  by_cases h : basis.decode v π p raw = some decoded
  · rw [if_pos (ha.2 h), if_pos h]
    let Q := retainedPaddedBranch (1 : Matrix (UseWord v × A) (UseWord v × A) ℂ) y k * a.prepare
    change Q * Matrix.vecMulVec ψ (star χ) * Qᴴ = Matrix.vecMulVec (F ψ) (star (F χ))
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
    let p' := padComponents (Positions v) (useBasisPad v basis ((padComponents (Positions v)).symm p))
    let G (u : C → ℂ) (b : A) :=
      basis.amplitude (fun x s => (P *ᵥ u) (x,s)) ((raw + p'.x) ∘ π) b
    have hy : (useReportWord v).symm y = raw + p'.x := by
      change (useReportWord v).symm (useReportWord v (raw + p'.x)) = raw + p'.x
      exact Equiv.symm_apply_apply _ _
    let s := PauliBinary.sign (k.2 ⬝ᵥ y)
    let t := PauliBinary.sign (if basis = .x then p.x ⬝ᵥ p.z else 0) *
      PauliBinary.sign (p'.z ⬝ᵥ (raw + p'.x))
    have hQ (u : C → ℂ) (b : A) : (Q *ᵥ u) b = s * G u b := by
      have e := physicalDirectUseRound_identity_amplitude v basis π P raw decoded p u b
      dsimp only at e
      change (Q *ᵥ u) b = s * basis.amplitude (fun x s => (P *ᵥ u) (x,s))
        ((useReportWord v).symm y ∘ π) b at e
      rw [hy] at e
      exact e
    have hF (u : C → ℂ) (b : A) : F u b = t * G u b := by
      have e := useBasisPad_amplitude v basis π ((padComponents (Positions v)).symm p)
        (fun x s => (P *ᵥ u) (x,s)) raw b
      rw [Equiv.apply_symm_apply] at e
      change F u b = PauliBinary.sign (if basis = .x then p.x ⬝ᵥ p.z else 0) *
        (PauliBinary.sign (p'.z ⬝ᵥ (raw + p'.x)) * G u b) at e
      simpa only [t, mul_assoc] using e
    have hₛ : s * star s = 1 := phase_unit' _
    have hₜ : t * star t = 1 := by
      dsimp only [t]
      rw [star_mul]
      rw [show ∀ a b : ℂ, a * b * (star b * star a) = (a * star a) * (b * star b) by
        intros; ring]
      rw [phase_unit', phase_unit', one_mul]
    ext b d
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, hQ, hF, star_mul]
    simp only [show ∀ a b c : ℂ, a * b * (star c * star a) = (a * star a) * (b * star c) by
      intros; ring, hₛ, hₜ, one_mul]
  · rw [if_neg (fun h' => h (ha.1 h')), if_neg h]

end QSampVerif.CCZInjection
