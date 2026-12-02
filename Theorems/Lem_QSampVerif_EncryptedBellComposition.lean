import Theorems.Lem_QSampVerif_EncryptedBellMeasurement

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix Classical

/-- The literal physical Bell operation on a pair of already encoded blocks. -/
noncomputable def measureRawPair {v : ℕ} {Ref : Type*}
    (ψ : Report v → Report v → Ref → ℂ) (raw : Report v × Report v) (r : Ref) : ℂ :=
  fourier (fun a (br : Report v × Ref) => ψ a (br.1 + a) br.2) raw.1 (raw.2, r)

private theorem measureRawPair_smul {v : ℕ} {Ref : Type*}
    (s : ℂ) (ψ : Report v → Report v → Ref → ℂ) (raw : Report v × Report v) (r : Ref) :
    measureRawPair (fun a b u => s * ψ a b u) raw r = s * measureRawPair ψ raw r := by
  unfold measureRawPair fourier
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem measureRawPair_zero {v : ℕ} {Ref : Type*} (raw : Report v × Report v) (r : Ref) :
    measureRawPair (fun _ _ _ => 0) raw r = 0 := by
  simp [measureRawPair, TrapCode.fourier]

/-- Pair of independently padded Steane blocks whose logical amplitudes may be entangled. -/
noncomputable def encodedPair {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (ψ : Bool × Bool → Ref → ℂ)
    (a b : Report v) (r : Ref) : ℂ :=
  encryptPair π p q (attachTrapsPair (steanePairAmplitude v ψ)) a b r

noncomputable def encodedPairKernel (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (a b : Report v) (u : Bool × Bool) : ℂ :=
  sign (p.z ⬝ᵥ (a + p.x) + q.z ⬝ᵥ (b + q.x)) *
    if zeroTraps (rawZIndex π p a) ∧ zeroTraps (rawZIndex π q b) then
      plusTrapScale (Fin (7 ^ v)) ^ 2 *
      ((CSS.logicalState v u.1).ofLp (bitsOfZMod (dataPart (rawZIndex π p a))) *
        (CSS.logicalState v u.2).ofLp (bitsOfZMod (dataPart (rawZIndex π q b)))) else 0

theorem encodedPair_as_kernel {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (p q : Pad (Positions v)) (ψ : Bool × Bool → Ref → ℂ)
    (a b : Report v) (r : Ref) :
    encodedPair v π p q ψ a b r = ∑ u, encodedPairKernel v π p q a b u * ψ u r := by
  unfold encodedPair encodedPairKernel encryptPair attachTrapsPair
  by_cases h : zeroTraps (rawZIndex π p a) ∧ zeroTraps (rawZIndex π q b)
  · simp only [if_pos h, steanePairAmplitude, encodeSteanePair, QAlgorithms.tensorVec,
      WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    ring
  · simp [h]

/-- One logical Bell contraction commutes with the actual ciphertext encoding
on an arbitrary jointly prepared second pair. -/
theorem logicalBell_encodedPair {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (ψ : (Bool × Bool) → (Bool × Bool) → Ref → ℂ)
    (xz : Bool × Bool) (a b : Report v) (r : Ref) :
    logicalBell (fun u (br : (Report v × Report v) × Ref) =>
      encodedPair v π p q (ψ u) br.1.1 br.1.2 br.2) xz ((a, b), r) =
      encodedPair v π p q (fun d t => logicalBell (fun c s => ψ c d s) xz t) a b r := by
  simp only [logicalBell, encodedPair_as_kernel, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring

noncomputable def bellScale (v : ℕ) (p q : Pad (Positions v))
    (raw : Report v × Report v) : ℂ :=
  xBranchScale v (cnotPadUpdate p q).1 raw.1 * zBranchScale v (cnotPadUpdate p q).2 raw.2

/-- Two literal encrypted Bell consumptions on different jointly prepared pairs. -/
noncomputable def encryptedBellTwice {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q k l : Pad (Positions v)) (ψ : (Bool × Bool) → (Bool × Bool) → Ref → ℂ)
    (raw : (Report v × Report v) × (Report v × Report v)) (r : Ref) : ℂ :=
  measureRawPair (fun a b r => encryptedBell v π p q
    (fun u (br : (Report v × Report v) × Ref) =>
      encodedPair v π k l (ψ u) br.1.1 br.1.2 br.2) raw.1 ((a, b), r)) raw.2 r

/-- Pair two accepted labels when neither constituent measurement rejects. -/
def decodeBoth {A B U V : Type*} (d : A → Option U) (e : B → Option V)
    (r : A × B) : Option (U × V) :=
  match d r.1 with
  | none => none
  | some u =>
    match e r.2 with
    | none => none
    | some v => some (u, v)

private theorem decodeBoth_eq_some {A B U V : Type*} (d : A → Option U) (e : B → Option V)
    (r : A × B) (uv : U × V) :
    decodeBoth d e r = some uv ↔ d r.1 = some uv.1 ∧ e r.2 = some uv.2 := by
  rcases r with ⟨a, b⟩
  rcases uv with ⟨u, v⟩
  unfold decodeBoth
  dsimp only
  cases d a <;> cases e b <;> simp

/-- Each pair of accepted raw Bell records yields its sequential ideal Bell branch.
The two raw-dependent factors are independent of the retained quantum state. -/
theorem encryptedBellTwice_branch {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q k l : Pad (Positions v)) (ψ : (Bool × Bool) → (Bool × Bool) → Ref → ℂ)
    (raw : (Report v × Report v) × (Report v × Report v)) (r : Ref) :
    encryptedBellTwice v π p q k l ψ raw r =
      match decodeBoth (decodeBell v π p q) (decodeBell v π k l) raw with
      | none => 0
      | some (d, e) => (bellScale v p q raw.1 * bellScale v k l raw.2) *
          logicalBell (fun b t => logicalBell (fun a s => ψ a b s) d t) e r := by
  unfold encryptedBellTwice decodeBoth
  cases hd : decodeBell v π p q raw.1 with
  | none =>
    have h : (fun a b r => encryptedBell v π p q
        (fun u (br : (Report v × Report v) × Ref) =>
          encodedPair v π k l (ψ u) br.1.1 br.1.2 br.2) raw.1 ((a, b), r)) =
        (fun _ _ _ => 0) := by
      funext a b t
      rw [encryptedBell_branch, hd]
    rw [h, measureRawPair_zero]
  | some d =>
    let φ (b : Bool × Bool) (t : Ref) := logicalBell (fun a s => ψ a b s) d t
    have h : (fun a b r => encryptedBell v π p q
        (fun u (br : (Report v × Report v) × Ref) =>
          encodedPair v π k l (ψ u) br.1.1 br.1.2 br.2) raw.1 ((a, b), r)) =
        (fun a b t => bellScale v p q raw.1 * encodedPair v π k l φ a b t) := by
      funext a b t
      rw [encryptedBell_branch, hd]
      dsimp only
      rw [logicalBell_encodedPair]
      rfl
    rw [h, measureRawPair_smul]
    change bellScale v p q raw.1 * encryptedBell v π k l φ raw.2 r = _
    rw [encryptedBell_branch]
    cases he : decodeBell v π k l raw.2 <;> simp [bellScale, mul_assoc, φ]

theorem reportWeight_decodeBoth {A B U V : Type*}
    [Fintype A] [Fintype B] [DecidableEq U] [DecidableEq V]
    (d : A → Option U) (e : B → Option V) (σ : A → ℂ) (τ : B → ℂ) (uv : U × V) :
    reportWeight (decodeBoth d e) (fun r => σ r.1 * τ r.2) uv =
      reportWeight d σ uv.1 * reportWeight e τ uv.2 := by
  simp only [reportWeight_eq_sum_ite, Fintype.sum_prod_type, norm_mul, mul_pow]
  have h (a : A) (b : B) :
      (if decodeBoth d e (a, b) = some uv then ‖σ a‖ ^ 2 * ‖τ b‖ ^ 2 else 0) =
        (if d a = some uv.1 then ‖σ a‖ ^ 2 else 0) *
        (if e b = some uv.2 then ‖τ b‖ ^ 2 else 0) := by
    by_cases ha : d a = some uv.1 <;> by_cases hb : e b = some uv.2 <;>
      simp [decodeBoth_eq_some, ha, hb]
  simp only [h, ← Finset.mul_sum, ← Finset.sum_mul]

private theorem decodeBell_eq_decodeBoth (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) :
    decodeBell v π p q = decodeBoth
      (decodeRawX (strictDecX (Steane.checks v)) π (cnotPadUpdate p q).1)
      (decodeRawZ (strictDecZ (Steane.checks v)) π (cnotPadUpdate p q).2) := by
  funext raw
  unfold decodeBell decodeBoth
  cases decodeRawX (strictDecX (Steane.checks v)) π (cnotPadUpdate p q).1 raw.1 <;>
    cases decodeRawZ (strictDecZ (Steane.checks v)) π (cnotPadUpdate p q).2 raw.2 <;> rfl

theorem reportWeight_bellScale (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (xz : Bool × Bool) :
    reportWeight (decodeBell v π p q) (bellScale v p q) xz = 1 := by
  unfold bellScale
  rw [decodeBell_eq_decodeBoth, reportWeight_decodeBoth, xBranchScale_weight, zBranchScale_weight, one_mul]

/-- The joint decoded record instrument for two literal encrypted Bell measurements,
including on an input entangled across both pairs and an arbitrary reference. -/
theorem reportDensity_encryptedBellTwice {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (p q k l : Pad (Positions v))
    (ψ : (Bool × Bool) → (Bool × Bool) → Ref → ℂ) (de : (Bool × Bool) × (Bool × Bool))
    (r s : Ref) :
    reportDensity (decodeBoth (decodeBell v π p q) (decodeBell v π k l))
      (encryptedBellTwice v π p q k l ψ) de r s =
      let φ (t : Ref) := logicalBell
        (fun b y => logicalBell (fun a x => ψ a b x) de.1 y) de.2 t
      φ r * star (φ s) := by
  let D := decodeBoth (decodeBell v π p q) (decodeBell v π k l)
  let B (u : (Bool × Bool) × (Bool × Bool)) (t : Ref) :=
    logicalBell (fun b y => logicalBell (fun a x => ψ a b x) u.1 y) u.2 t
  let S (raw : (Report v × Report v) × (Report v × Report v)) :=
    bellScale v p q raw.1 * bellScale v k l raw.2
  have hraw (raw : (Report v × Report v) × (Report v × Report v))
      (hd : D raw = some de) (t : Ref) :
      encryptedBellTwice v π p q k l ψ raw t = S raw * B de t := by
    rw [encryptedBellTwice_branch]
    change decodeBoth (decodeBell v π p q) (decodeBell v π k l) raw = some de at hd
    rw [hd]
  have hweight : reportWeight D S de = 1 := by
    dsimp only [D, S]
    rw [reportWeight_decodeBoth, reportWeight_bellScale, reportWeight_bellScale, one_mul]
  exact reportDensity_of_scalars D (encryptedBellTwice v π p q k l ψ) S B de hraw hweight r s

end QSampVerif.TrapCode
