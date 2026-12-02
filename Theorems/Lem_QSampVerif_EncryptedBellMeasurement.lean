import Theorems.Lem_QSampVerif_TrapCodeReportAggregation

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix Classical

abbrev Positions (v : ℕ) := Fin 3 × Fin (7 ^ v)
abbrev Report (v : ℕ) := BinaryWord (Positions v)

/-- The ideal Bell measurement applies CNOT followed by X/Z reports on its first/second wire. -/
noncomputable def logicalBell {Ref : Type*} (ψ : Bool × Bool → Ref → ℂ)
    (xz : Bool × Bool) (r : Ref) : ℂ :=
  ∑ d, hadamard xz.1 d * ψ (d, xor d xz.2) r

/-- Literal encrypted Bell measurement, indexed by the two fine-grained reported strings. -/
noncomputable def encryptedBell {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (ψ : Bool × Bool → Ref → ℂ)
    (raw : Report v × Report v) (r : Ref) : ℂ :=
  fourier (fun a (br : Report v × Ref) =>
    cnot (encryptPair π p q (attachTrapsPair (steanePairAmplitude v ψ))) a br.1 br.2)
      raw.1 (raw.2, r)

/-- Both trap/code checks must accept before a logical Bell report is produced. -/
noncomputable def decodeBell (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (raw : Report v × Report v) : Option (Bool × Bool) := do
  let x ← decodeRawX (strictDecX (Steane.checks v)) π (cnotPadUpdate p q).1 raw.1
  let z ← decodeRawZ (strictDecZ (Steane.checks v)) π (cnotPadUpdate p q).2 raw.2
  return (x, z)

private noncomputable def encryptedBlock {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (p : Pad (Positions v)) (ψ : Bool → Ref → ℂ) : Report v → Ref → ℂ :=
  encrypt π p (encodeWithTraps v ψ)

private theorem steanePairAmplitude_apply {Ref : Type*} (v : ℕ)
    (ψ : Bool × Bool → Ref → ℂ) (a b : BinaryWord (Fin (7 ^ v))) (r : Ref) :
    steanePairAmplitude v ψ a b r =
      ∑ d : Bool, (CSS.logicalState v d).ofLp (bitsOfZMod a) *
        ∑ e : Bool, (CSS.logicalState v e).ofLp (bitsOfZMod b) * ψ (d, e) r := by
  simp only [steanePairAmplitude, encodeSteanePair, QAlgorithms.tensorVec, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro e _
  ring

private theorem encryptPair_attachTrapsPair {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (p q : Pad (Positions v))
    (ψ : Bool × Bool → Ref → ℂ) (a b : Report v) (r : Ref) :
    encryptPair π p q (attachTrapsPair (steanePairAmplitude v ψ)) a b r =
      encryptedBlock v π p (fun d (br : Report v × Ref) =>
        encryptedBlock v π q (fun e t => ψ (d, e) t) br.1 br.2) a (b, r) := by
  unfold encryptedBlock encryptPair encrypt encodeWithTraps attachTrapsPair
  simp only [sign_add, steanePairAmplitude_apply]
  by_cases ha : zeroTraps (rawZIndex π p a)
  · by_cases hb : zeroTraps (rawZIndex π q b)
    · simp only [ha, hb, true_and, if_true, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro e _
      ring
    · simp [ha, hb]
  · simp [ha]

/-- Each accepted raw pair has precisely the matching ideal Bell amplitude times two scalars.
Rejection has zero amplitude for every reference basis entry. -/
theorem encryptedBell_branch {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (ψ : Bool × Bool → Ref → ℂ)
    (raw : Report v × Report v) (r : Ref) :
    encryptedBell v π p q ψ raw r = match decodeBell v π p q raw with
    | none => 0
    | some xz =>
      (xBranchScale v (cnotPadUpdate p q).1 raw.1 *
        zBranchScale v (cnotPadUpdate p q).2 raw.2) * logicalBell ψ xz r := by
  let p' := (cnotPadUpdate p q).1
  let q' := (cnotPadUpdate p q).2
  let φ (d : Bool) (br : Report v × Ref) :=
    encryptedBlock v π q' (fun e t => ψ (d, xor d e) t) br.1 br.2
  unfold encryptedBell
  have hCnot : (fun a (br : Report v × Ref) =>
      cnot (encryptPair π p q (attachTrapsPair (steanePairAmplitude v ψ))) a br.1 br.2) =
      encryptedBlock v π p' φ := by
    funext a br
    rw [homomorphicCNOT_encoded, encryptPair_attachTrapsPair]
  rw [hCnot]
  unfold encryptedBlock
  rw [decodeRawX_branch]
  change _ = match (do
    let x ← decodeRawX (strictDecX (Steane.checks v)) π p' raw.1
    let z ← decodeRawZ (strictDecZ (Steane.checks v)) π q' raw.2
    pure (x, z)) with
    | none => 0
    | some xz => (xBranchScale v p' raw.1 * zBranchScale v q' raw.2) * logicalBell ψ xz r
  cases hx : decodeRawX (strictDecX (Steane.checks v)) π p' raw.1 with
  | none => rfl
  | some x =>
    have hZ (d : Bool) : φ d (raw.2, r) =
        match decodeRawZ (strictDecZ (Steane.checks v)) π q' raw.2 with
        | none => 0
        | some z => zBranchScale v q' raw.2 * ψ (d, xor d z) r := by
      exact decodeRawZ_branch v π q' (fun e t => ψ (d, xor d e) t) raw.2 r
    simp only [hZ]
    cases hz : decodeRawZ (strictDecZ (Steane.checks v)) π q' raw.2 with
    | none => simp
    | some z =>
      change xBranchScale v p' raw.1 * (∑ d, hadamard x d *
        (zBranchScale v q' raw.2 * ψ (d, xor d z) r)) = _
      simp only [logicalBell, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      ring

private theorem decodeBell_eq_some_iff (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (raw : Report v × Report v) (xz : Bool × Bool) :
    decodeBell v π p q raw = some xz ↔
      decodeRawX (strictDecX (Steane.checks v)) π (cnotPadUpdate p q).1 raw.1 = some xz.1 ∧
      decodeRawZ (strictDecZ (Steane.checks v)) π (cnotPadUpdate p q).2 raw.2 = some xz.2 := by
  rcases raw with ⟨a, b⟩
  rcases xz with ⟨x, z⟩
  unfold decodeBell
  dsimp only
  cases decodeRawX (strictDecX (Steane.checks v)) π (cnotPadUpdate p q).1 a <;>
    cases decodeRawZ (strictDecZ (Steane.checks v)) π (cnotPadUpdate p q).2 b <;> simp

/-- Erase both raw records after using the decoded Bell bits for the continuation. -/
theorem reportDensity_encryptedBell {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (ψ : Bool × Bool → Ref → ℂ)
    (xz : Bool × Bool) (r s : Ref) :
    reportDensity (decodeBell v π p q) (encryptedBell v π p q ψ) xz r s =
      logicalBell ψ xz r * star (logicalBell ψ xz s) := by
  let sx := xBranchScale v (cnotPadUpdate p q).1
  let sz := zBranchScale v (cnotPadUpdate p q).2
  let dx := decodeRawX (strictDecX (Steane.checks v)) π (cnotPadUpdate p q).1
  let dz := decodeRawZ (strictDecZ (Steane.checks v)) π (cnotPadUpdate p q).2
  refine reportDensity_of_scalars _ _ (fun raw => sx raw.1 * sz raw.2) (logicalBell ψ) xz ?_ ?_ r s
  · intro raw h t
    rw [encryptedBell_branch, h]
  · have he (raw : Report v × Report v) :
        decodeBell v π p q raw = some xz ↔ dx raw.1 = some xz.1 ∧ dz raw.2 = some xz.2 :=
      decodeBell_eq_some_iff v π p q raw xz
    simp only [reportWeight, Finset.sum_filter, Fintype.sum_prod_type, he, norm_mul, mul_pow]
    have hs (a b : Report v) :
        (if dx a = some xz.1 ∧ dz b = some xz.2 then ‖sx a‖ ^ 2 * ‖sz b‖ ^ 2 else 0) =
          (if dx a = some xz.1 then ‖sx a‖ ^ 2 else 0) *
          (if dz b = some xz.2 then ‖sz b‖ ^ 2 else 0) := by
      by_cases hx : dx a = some xz.1 <;> by_cases hz : dz b = some xz.2 <;> simp [hx, hz]
    simp only [hs, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← reportWeight_eq_sum_ite dx sx xz.1, ← reportWeight_eq_sum_ite dz sz xz.2,
      show reportWeight dx sx xz.1 = 1 from xBranchScale_weight v π (cnotPadUpdate p q).1 xz.1,
      show reportWeight dz sz xz.2 = 1 from zBranchScale_weight v π (cnotPadUpdate p q).2 xz.2,
      one_mul]

private noncomputable def encryptedResourceInput {Ref : Type*}
    (v : ℕ) (π : Equiv.Perm (Positions v)) (k : Pad (Positions v))
    (U : Matrix Bool Bool ℂ) (ψ : Bool → Ref → ℂ)
    (ij : Bool × Bool) (or : Report v × Ref) : ℂ :=
  encryptedBlock v π k (fun o r => (↑(Real.sqrt 2) : ℂ)⁻¹ * U o ij.2 * ψ ij.1 r) or.1 or.2

/-- The third register (the second endpoint) stays encrypted when consuming an encoded
Choi resource. Its reference carries the output ciphertext coordinates and any spectator. -/
theorem reportDensity_encryptedBell_resource {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (p q k : Pad (Positions v))
    (U : Matrix Bool Bool ℂ) (ψ : Bool → Ref → ℂ) (xz : Bool × Bool)
    (a b : Report v) (r s : Ref) :
    reportDensity (decodeBell v π p q)
      (encryptedBell v π p q (encryptedResourceInput v π k U ψ)) xz (a, r) (b, s) =
      let φ o t := ∑ d, hadamard xz.1 d *
        ((↑(Real.sqrt 2) : ℂ)⁻¹ * U o (xor d xz.2) * ψ d t)
      encrypt π k (encodeWithTraps v φ) a r * star (encrypt π k (encodeWithTraps v φ) b s) := by
  rw [reportDensity_encryptedBell]
  dsimp only
  have h (c : Report v) (t : Ref) :
      logicalBell (encryptedResourceInput v π k U ψ) xz (c, t) =
        encrypt π k (encodeWithTraps v (fun o t => ∑ d, hadamard xz.1 d *
          ((↑(Real.sqrt 2) : ℂ)⁻¹ * U o (xor d xz.2) * ψ d t))) c t := by
    unfold logicalBell encryptedResourceInput encryptedBlock encrypt encodeWithTraps
    by_cases ht : zeroTraps (rawZIndex π k c)
    · simp only [if_pos ht, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro e _
      ring
    · simp [ht]
  rw [h, h]

private noncomputable def boolPhase (x d : Bool) : ℂ := if x && d then -1 else 1

/-- A single Bell branch through an EPR pair with a gate on the output endpoint. -/
theorem logicalBell_chosenResource {Ref : Type*}
    (U : Matrix Bool Bool ℂ) (ψ : Bool → Ref → ℂ) (x z o : Bool) (r : Ref) :
    (∑ d, hadamard x d * ((↑(Real.sqrt 2) : ℂ)⁻¹ * U o (xor d z) * ψ d r)) =
      (2 : ℂ)⁻¹ * ∑ d, U o d * (boolPhase x (xor d z) * ψ (xor d z) r) := by
  have hhalf : ((↑(Real.sqrt 2) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  change _ = _
  rw [← hhalf]
  cases x <;> cases z <;>
    simp [hadamard, boolPhase] <;> ring

/-- Applying H to the teleported frame exchanges the report labels and contributes a
global sign when both bits are set. This sign disappears from the density matrix. -/
theorem logicalBell_hadamardResource {Ref : Type*}
    (ψ : Bool → Ref → ℂ) (x z o : Bool) (r : Ref) :
    (∑ d, hadamard x d * ((↑(Real.sqrt 2) : ℂ)⁻¹ * hadamard o (xor d z) * ψ d r)) =
      ((2 : ℂ)⁻¹ * boolPhase x z) *
        (boolPhase z (xor o x) * ∑ d, hadamard (xor o x) d * ψ d r) := by
  rw [logicalBell_chosenResource]
  cases x <;> cases z <;> cases o <;>
    simp [hadamard, boolPhase] <;> ring

end QSampVerif.TrapCode
