import Theorems.Lem_QSampVerif_DistillationAdaptiveTwirl
import Theorems.Lem_QSampVerif_DistillationOuterResidual
import Theorems.Lem_QSampVerif_CCZUseReferenceKernel
import Theorems.Lem_QSampVerif_TrapCodeLowWeight
import Theorems.Lem_QSampVerif_EncryptedBellMeasurement

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open Distillation TrapCode PauliBinary
open scoped Classical Matrix

private abbrev Binary (n : ℕ) := Fin n → ZMod 2
private abbrev Masks (n : ℕ) := Binary n × Binary n
private abbrev Density (V : Type*) := Matrix V V ℂ

/-- A fixed raw-report branch can consume a differently sized fresh pad at each
round. The powers of two here count physical measured wires. -/
structure UseFreshRound (In Prep Out Report : Type*) (m : ℕ) where
  prepare : Matrix (Binary m × Prep) In ℂ
  attack : Matrix (Binary m × (Report × Out)) (Binary m × Prep) ℂ
  accept : Report → Finset (Binary m)
  raw : Report

/-- One simultaneous assignment of the original fresh pads to a fixed report path. -/
def followUsePathAt {V K : ℕ → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module ℂ (V i)]
    (step : ∀ i, K i → V i →ₗ[ℂ] V (i + 1)) :
    (n : ℕ) → (∀ i : Fin n, K i) → V 0 →ₗ[ℂ] V n
  | 0, _ => LinearMap.id
  | n + 1, p => (step n (p (Fin.last n))).comp (followUsePathAt step n (fun j => p j.castSucc))

private def splitUseLast (K : ℕ → Type*) (n : ℕ) :
    (∀ i : Fin (n + 1), K i) ≃ ((∀ i : Fin n, K i) × K n) where
  toFun p := (Fin.init p, p (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv := Fin.snoc_init_self
  right_inv p :=
    Prod.ext (Fin.init_snoc (α := fun i : Fin (n + 1) => K i) p.2 p.1)
      (Fin.snoc_last (α := fun i : Fin (n + 1) => K i) p.2 p.1)

private theorem averageComposition {A B C P Q : Type*}
    [AddCommMonoid A] [Module ℂ A] [AddCommMonoid B] [Module ℂ B]
    [AddCommMonoid C] [Module ℂ C] [Fintype P] [Fintype Q]
    (a b : ℂ) (g : P → A →ₗ[ℂ] B) (f : Q → B →ₗ[ℂ] C) :
    (a * b) • (∑ p, ∑ q, (f q).comp (g p)) =
      (b • ∑ q, f q).comp (a • ∑ p, g p) := by
  ext ρ
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    map_sum, map_smul, ← Finset.smul_sum, smul_smul]

/-- Independently averaging the originally assigned pads gives the staged average
even when the widths and the remaining quantum registers change at each cut. -/
theorem followUsePath_explicit_average {V K : ℕ → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module ℂ (V i)] [∀ i, Fintype (K i)]
    (step : ∀ i, K i → V i →ₗ[ℂ] V (i + 1)) (n : ℕ) :
    (∏ i ∈ Finset.range n, (Fintype.card (K i) : ℂ)⁻¹) • ∑ p, followUsePathAt step n p =
      followUsePath (fun i => (Fintype.card (K i) : ℂ)⁻¹ • ∑ p, step i p) n := by
  induction n with
  | zero => simp [followUsePathAt, followUsePath]
  | succ n ih =>
    let e := splitUseLast K n
    simp only [followUsePathAt]
    have hReindex :
        (∑ p : ∀ i : Fin (n + 1), K i,
          (step n (p (Fin.last n))).comp (followUsePathAt step n (fun j => p j.castSucc))) =
        ∑ p : (∀ i : Fin n, K i) × K n, (step n p.2).comp (followUsePathAt step n p.1) :=
      Equiv.sum_comp e (fun p => (step n p.2).comp (followUsePathAt step n p.1))
    rw [hReindex, Fintype.sum_prod_type, Finset.prod_range_succ, averageComposition, ih]
    rfl

/-- The exact physical pad average at one complete original history equals the
partial Pauli twirl followed along that history. Each round may use a different
number of consumed packets and have a different input/output dimension. -/
theorem freshUsePath_eq_twirl {V A R : ℕ → Type*}
    [∀ i, Fintype (V i)] [∀ i, Fintype (A i)]
    (m : ℕ → ℕ) (round : ∀ i, UseFreshRound (V i) (A i) (V (i + 1)) (R i) (m i)) (n : ℕ) :
    (∏ i ∈ Finset.range n, (Fintype.card (Masks (m i)) : ℂ)⁻¹) •
      (∑ p, followUsePathAt
        (fun i k => acceptingPhysicalRoundAt (round i).prepare (round i).attack (round i).accept (round i).raw k) n p) =
      followUsePath
        (fun i => acceptingTwirlRound (round i).prepare (round i).attack (round i).accept (round i).raw) n := by
  rw [followUsePath_explicit_average]
  apply congrArg (fun p => followUsePath p n)
  funext i
  rw [← acceptingPhysicalRound_average, acceptingPhysicalRound_eq_twirl]

/-- Copy the actual computational-basis readout to the retained public record.
A prior Fourier basis rotation handles an X-basis packet. -/
def keepMeasuredWord {m : ℕ} {A B : Type*}
    (M : Matrix (Binary m × B) (Binary m × A) ℂ) :
    Matrix (Binary m × (Binary m × B)) (Binary m × A) ℂ :=
  Matrix.of fun row x => if row.1 = row.2.1 then M (row.1,row.2.2) x else 0

/-- Retaining the measured word itself does not spend any additional Kraus budget. -/
theorem keepMeasuredWord_effect {m : ℕ} {A B : Type*} [Fintype B]
    (M : Matrix (Binary m × B) (Binary m × A) ℂ) :
    (keepMeasuredWord M)ᴴ * keepMeasuredWord M = Mᴴ * M := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, keepMeasuredWord, Matrix.of_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h (b : Binary m) (z : B) :
      star (if a = b then M (a,z) x else 0) * (if a = b then M (a,z) y else 0) =
        if a = b then star (M (a,z) x) * M (a,z) y else 0 := by
    by_cases hab : a = b <;> simp [hab]
  simp only [h]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem retainedPaddedBranch_keepMeasuredWord {m : ℕ} {A B : Type*}
    (M : Matrix (Binary m × B) (Binary m × A) ℂ) (raw : Binary m)
    (p : Masks m) (y : Binary m) (b : B) (x : Binary m × A) :
    retainedPaddedBranch (keepMeasuredWord M) y p (raw,b) x =
      if y + p.1 = raw then retainedPaddedBranch M y p b x else 0 := by
  unfold retainedPaddedBranch keepMeasuredWord
  simp only [Matrix.of_apply, ite_mul, zero_mul]

private theorem addXorSelf {m : ℕ} (p : Binary m) : p + p = 0 :=
  funext fun i => (by decide : ∀ x : ZMod 2, x + x = 0) (p i)

/-- On the physical fixed-pad path, the retained raw report selects exactly the
decoded word obtained by XORing the consumed X pad. Its strict verifier check
determines whether the original encrypted branch is included. -/
theorem acceptingPhysicalRoundAt_keepMeasuredWord {m : ℕ} {C A B : Type*}
    [Fintype C] [Fintype A]
    (pre : Matrix (Binary m × A) C ℂ) (M : Matrix (Binary m × B) (Binary m × A) ℂ)
    (accept : Binary m → Finset (Binary m)) (raw : Binary m) (p : Masks m)
    (ρ : Density C) :
    acceptingPhysicalRoundAt pre (keepMeasuredWord M) accept raw p ρ =
      if raw + p.1 ∈ accept raw then
        let K := retainedPaddedBranch M (raw + p.1) p * pre
        K * ρ * Kᴴ
      else 0 := by
  have hEq (y : Binary m) : y + p.1 = raw ↔ y = raw + p.1 := by
    constructor
    · intro h
      rw [← h, add_assoc, addXorSelf, add_zero]
    · intro h
      rw [h, add_assoc, addXorSelf, add_zero]
  ext u v
  unfold acceptingPhysicalRoundAt
  simp only [LinearMap.comp_apply, LinearMap.sum_apply]
  change (∑ y ∈ accept raw,
    (retainedPaddedBranch (keepMeasuredWord M) y p * pre) * ρ *
      (retainedPaddedBranch (keepMeasuredWord M) y p * pre)ᴴ) (raw,u) (raw,v) = _
  simp only [Matrix.sum_apply]
  have hAt (y : Binary m) (w : B) (x : C) :
      (retainedPaddedBranch (keepMeasuredWord M) y p * pre) (raw,w) x =
      if y = raw + p.1 then (retainedPaddedBranch M y p * pre) w x else 0 := by
    simp only [Matrix.mul_apply, retainedPaddedBranch_keepMeasuredWord, hEq, ite_mul, zero_mul]
    split <;> simp
  have hBranch (y : Binary m) :
      (((retainedPaddedBranch (keepMeasuredWord M) y p * pre) * ρ *
        (retainedPaddedBranch (keepMeasuredWord M) y p * pre)ᴴ) (raw,u) (raw,v)) =
      if y = raw + p.1 then
        ((retainedPaddedBranch M y p * pre) * ρ * (retainedPaddedBranch M y p * pre)ᴴ) u v
      else 0 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hAt]
    split <;> simp
  simp only [hBranch, Finset.sum_ite_eq']
  by_cases h : raw + p.1 ∈ accept raw <;> simp [h]

/-- The literal flattening of a trap packet into the measured binary-word index. -/
def useReportWord (v : ℕ) : Report v ≃ Binary (3 * 7 ^ v) :=
  Equiv.arrowCongr finProdFinEquiv (Equiv.refl (ZMod 2))

/-- The postselected unpadded physical words for the actual strict X or Z decoder. -/
noncomputable def strictUseMeasurementWords (B : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Positions v)) (decoded : Bool) : Finset (Binary (3 * 7 ^ v)) :=
  Finset.univ.filter fun y => B.decode v π ⟨0,0⟩ ((useReportWord v).symm y) = some decoded

private theorem decodeRawUnpad (B : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Positions v)) (p : Pad (Positions v)) (raw : Report v) :
    B.decode v π p raw = B.decode v π ⟨0,0⟩ (raw + B.flipMask p) := by
  cases B
  · simp only [MeasurementBasis.decode, MeasurementBasis.flipMask, decodeRawZ, rawZIndex, add_zero]
    by_cases h : zeroTraps ((raw + p.x) ∘ π) <;> simp only [h, if_true, if_false]
  · simp only [MeasurementBasis.decode, MeasurementBasis.flipMask, decodeRawX, rawXIndex, add_zero]
    by_cases h : plusPart ((raw + p.z) ∘ π) = 0 <;> simp only [h, if_true, if_false]

/-- Physical word selection of the fresh-pad twirl agrees exactly with a decoded
bit from the strict trap and inner-code check of the original basis report. -/
theorem strictUseMeasurementWords_iff (B : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Positions v)) (p : Pad (Positions v)) (raw : Report v) (b : Bool) :
    useReportWord v raw + useReportWord v (B.flipMask p) ∈ strictUseMeasurementWords B v π b ↔
      B.decode v π p raw = some b := by
  have h : useReportWord v raw + useReportWord v (B.flipMask p) =
      useReportWord v (raw + B.flipMask p) := rfl
  rw [h]
  simp only [strictUseMeasurementWords, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.symm_apply_apply, ← decodeRawUnpad]

private theorem conj_reportSlice {C R B : Type*} [Fintype C]
    (M : Matrix (R × B) C ℂ) (ρ : Density C) (raw : R) :
    (M * ρ * Mᴴ).submatrix (fun b => (raw,b)) (fun b => (raw,b)) =
      (M.submatrix (fun b => (raw,b)) id) * ρ * (M.submatrix (fun b => (raw,b)) id)ᴴ := by
  ext a b
  rfl

private theorem sign_weight_one (x : ZMod 2) :
    PauliBinary.sign x * star (PauliBinary.sign x) = 1 := by
  have h : x = 0 ∨ x = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) x
  rcases h with rfl | rfl <;> simp

/-- A twirled round has a single ciphertext residual for each original raw report
and fixed Pauli label. It can be kept outside the sum over all accepted decoded
words of that same report. The matrix dimensions may change across the round. -/
theorem acceptingTwirlRound_sharedResidual {m : ℕ} {C A R B : Type*}
    [Fintype C] [Fintype A] [DecidableEq A]
    (pre : Matrix (Binary m × A) C ℂ)
    (M : Matrix (Binary m × (R × B)) (Binary m × A) ℂ)
    (accept : R → Finset (Binary m)) (raw : R) (ρ : Density C) :
    acceptingTwirlRound pre M accept raw ρ =
      ∑ q : Masks m, let G := retainedPauliResidual M q raw
        G * (∑ y ∈ accept raw, let J := measuredWordSlice (A := A) (y + q.1) * pre
          J * ρ * Jᴴ) * Gᴴ := by
  unfold acceptingTwirlRound
  simp only [LinearMap.comp_apply, LinearMap.sum_apply]
  change (∑ q : Masks m, ∑ y ∈ accept raw,
    let K := retainedDecodedPauliBranch (measuredPauliCoeff M) y q * pre
    K * ρ * Kᴴ).submatrix (fun b => (raw,b)) (fun b => (raw,b)) = _
  ext u v
  simp only [Matrix.submatrix_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro q _
  let G := retainedPauliResidual M q raw
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro y _
  let P := retainedDecodedPauliBranch (measuredPauliCoeff M) y q
  let J := measuredWordSlice (A := A) (y + q.1) * pre
  let L := P * pre
  let s := PauliBinary.sign (q.2 ⬝ᵥ (y + q.1))
  change (L * ρ * Lᴴ) (raw,u) (raw,v) = (G * (J * ρ * Jᴴ) * Gᴴ) u v
  have hP : L.submatrix (fun b => (raw,b)) id = s • (G * J) := by
    have hSplit : L.submatrix (fun b => (raw,b)) id =
        (P.submatrix (fun b => (raw,b)) id) * pre := by
      ext a b
      rfl
    rw [hSplit, retainedDecodedPauliBranch_factor M y q raw]
    simp only [Matrix.smul_mul]
    exact congrArg (s • ·) (Matrix.mul_assoc G (measuredWordSlice (y + q.1)) pre)
  have hL := congrArg (fun F : Matrix B B ℂ => F u v) (conj_reportSlice L ρ raw)
  change (L * ρ * Lᴴ) (raw,u) (raw,v) = _ at hL
  rw [hL, hP]
  simp only [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [mul_comm (star s), sign_weight_one, one_smul]

end QSampVerif.CCZInjection
