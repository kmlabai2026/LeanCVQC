import Theorems.Lem_QSampVerif_EncryptedHadamard
import Theorems.Lem_QSampVerif_Section11ZeroEncoding

set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix

/-- The ideal single-qubit H may act on a data qubit entangled with arbitrary
retained registers. -/
noncomputable def logicalHadamard {Ref : Type*} (ψ : Bool → Ref → ℂ) (o : Bool) (r : Ref) : ℂ :=
  ∑ d, hadamard o d * ψ d r

theorem encryptedTrap_sum {Ref T : Type*} [Fintype T] (v : ℕ)
    (π : Equiv.Perm (Positions v)) (p : Pad (Positions v))
    (c : T → ℂ) (ψ : T → Bool → Ref → ℂ) (u : Report v) (r : Ref) :
    (∑ d, c d * encrypt π p (encodeWithTraps v (ψ d)) u r) =
      encrypt π p (encodeWithTraps v (fun b t => ∑ d, c d * ψ d b t)) u r := by
  classical
  unfold encrypt encodeWithTraps
  by_cases hu : zeroTraps (rawZIndex π p u)
  · simp only [if_pos hu, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro d _
    ring
  · simp [hu]

private noncomputable def hBellPhase (xz : Bool × Bool) : ℂ := if xz.1 && xz.2 then -1 else 1

/-- The unnormalized scalar at the exact raw X/Z report. The measured pad keys
are the original fixed keys updated by the aligned CNOT. -/
noncomputable def authenticatedHadamardCoeff (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q k : Pad (Positions v)) (raw : Report v × Report v) (xz : Bool × Bool) : ℂ :=
  (xBranchScale v (cnotPadUpdate p q).1 raw.1 * zBranchScale v (cnotPadUpdate p q).2 raw.2) *
    (((2 : ℂ)⁻¹ * hBellPhase xz) * sign (k.z ⬝ᵥ logicalPhysicalMask π xz.1))

/-- The literal physical H magic-state consumption sends no corrective gate
to the prover. The initial gate is the aligned encrypted CNOT, and its first
and second ciphertext registers are measured in X and Z, respectively. -/
noncomputable def authenticatedHadamardBranch {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (input first second : Pad (Positions v)) (ψ : Bool → Ref → ℂ)
    (raw : Report v × Report v) (out : Report v) (r : Ref) : ℂ :=
  encryptedBell v π input first (hadamardMagicInput v π second ψ) raw (out,r)

private theorem logicalBell_hadamardMagicInput {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (k : Pad (Positions v)) (ψ : Bool → Ref → ℂ)
    (xz : Bool × Bool) (out : Report v) (r : Ref) :
    logicalBell (hadamardMagicInput v π k ψ) xz (out,r) =
      (((2 : ℂ)⁻¹ * hBellPhase xz) * sign (k.z ⬝ᵥ logicalPhysicalMask π xz.1)) *
        encrypt π (absorbLogicalFrame π k xz.1 xz.2) (encodeWithTraps v (logicalHadamard ψ)) out r := by
  unfold logicalBell hadamardMagicInput
  rw [encryptedTrap_sum]
  have h (o : Bool) (t : Ref) :
      (∑ d, hadamard xz.1 d * ((↑(Real.sqrt 2) : ℂ)⁻¹ * hadamard o (xor d xz.2) * ψ d t)) =
        ((2 : ℂ)⁻¹ * hBellPhase xz) * logicalFrame xz.1 xz.2 (logicalHadamard ψ) o t :=
    logicalBell_hadamardResource ψ xz.1 xz.2 o t
  simp only [mul_assoc] at h
  have he : (fun o t => ∑ d, hadamard xz.1 d * ((↑(Real.sqrt 2) : ℂ)⁻¹ * hadamard o (xor d xz.2) * ψ d t)) =
      fun o t => ((2 : ℂ)⁻¹ * hBellPhase xz) * logicalFrame xz.1 xz.2 (logicalHadamard ψ) o t := by
    funext o t
    simpa only [mul_assoc] using h o t
  rw [he, encrypt_encoded_scale, encrypt_encodeWithTraps_frame]
  simp only [mul_assoc]

/-- Exact honest H correctness for every incoming pad and every raw report.
Rejected reports have zero amplitude. An accepted report leaves the ideal H
state under the verifier's exact updated key, with coherent spectators intact. -/
theorem authenticatedHadamardBranch_factor {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (input first second : Pad (Positions v)) (ψ : Bool → Ref → ℂ)
    (raw : Report v × Report v) (out : Report v) (r : Ref) :
    authenticatedHadamardBranch v π input first second ψ raw out r =
      match decodeBell v π input first raw with
      | none => 0
      | some xz => authenticatedHadamardCoeff v π input first second raw xz *
          encrypt π (absorbLogicalFrame π second xz.1 xz.2)
            (encodeWithTraps v (logicalHadamard ψ)) out r := by
  unfold authenticatedHadamardBranch
  rw [encryptedBell_branch]
  cases h : decodeBell v π input first raw with
  | none => rfl
  | some xz =>
    simp only [logicalBell_hadamardMagicInput, authenticatedHadamardCoeff, mul_assoc]

/-- Rejected physical reports have zero branch coefficient. -/
noncomputable def authenticatedHadamardScale (v : ℕ) (π : Equiv.Perm (Positions v))
    (input first second : Pad (Positions v)) (raw : Report v × Report v) : ℂ :=
  match decodeBell v π input first raw with
  | none => 0
  | some xz => authenticatedHadamardCoeff v π input first second raw xz

private theorem hadamardCoeff_weight (v : ℕ) (π : Equiv.Perm (Positions v))
    (input first second : Pad (Positions v)) (raw : Report v × Report v) (xz : Bool × Bool) :
    ‖authenticatedHadamardCoeff v π input first second raw xz‖ ^ 2 =
      (1/4 : ℝ) * (‖xBranchScale v (cnotPadUpdate input first).1 raw.1‖ ^ 2 *
        ‖zBranchScale v (cnotPadUpdate input first).2 raw.2‖ ^ 2) := by
  have hSign (b : ZMod 2) : ‖sign b‖ = 1 := by
    by_cases hb : b = 0 <;> simp [sign, hb]
  have hPhase : ‖hBellPhase xz‖ = 1 := by
    unfold hBellPhase
    split <;> simp
  simp only [authenticatedHadamardCoeff, norm_mul, norm_inv, Complex.norm_ofNat, hSign, hPhase, mul_one,
    mul_pow, inv_pow]
  ring

/-- Changing the retained receiver key preserves the weight of each
fixed original physical Hadamard reply. -/
theorem authenticatedHadamardScale_receiver_weight (v : ℕ) (π : Equiv.Perm (Positions v))
    (input first second other : Pad (Positions v)) (raw : Report v × Report v) :
    ‖authenticatedHadamardScale v π input first second raw‖ ^ 2 =
      ‖authenticatedHadamardScale v π input first other raw‖ ^ 2 := by
  unfold authenticatedHadamardScale
  cases h : decodeBell v π input first raw with
  | none => rfl
  | some b => simp only [hadamardCoeff_weight]

private theorem someWeight {Ω : Type*} [Fintype Ω] (d : Ω → Option Bool) (s : Ω → ℂ)
    (h : ∀ b, reportWeight d s b = 1) :
    (∑ r, if (d r).isSome then ‖s r‖^2 else 0) = 2 := by
  classical
  calc
    _ = ∑ r, ∑ b : Bool, if d r = some b then ‖s r‖^2 else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      cases hd : d r with
      | none => simp
      | some b => simp
    _ = _ := by rw [Finset.sum_comm]; simp only [← reportWeight_eq_sum_ite, h]; norm_num

/-- A physical H consumption has total branch weight exactly one for every
choice of its original ciphertext keys. -/
theorem authenticatedHadamardScale_weight (v : ℕ) (π : Equiv.Perm (Positions v))
    (input first second : Pad (Positions v)) :
    (∑ raw, ‖authenticatedHadamardScale v π input first second raw‖ ^ 2) = 1 := by
  classical
  let k := cnotPadUpdate input first
  let dx := decodeRawX (strictDecX (Steane.checks v)) π k.1
  let dz := decodeRawZ (strictDecZ (Steane.checks v)) π k.2
  let X u := if (dx u).isSome then ‖xBranchScale v k.1 u‖ ^ 2 else 0
  let Z w := if (dz w).isSome then ‖zBranchScale v k.2 w‖ ^ 2 else 0
  have hx : (∑ u, X u) = 2 := someWeight dx _ (xBranchScale_weight v π k.1)
  have hz : (∑ w, Z w) = 2 := someWeight dz _ (zBranchScale_weight v π k.2)
  have h (u w : Report v) : ‖authenticatedHadamardScale v π input first second (u,w)‖ ^ 2 =
      (1/4 : ℝ) * (X u * Z w) := by
    unfold authenticatedHadamardScale
    change ‖(match (do let x ← dx u; let z ← dz w; pure (x,z)) with
      | none => 0 | some xz => authenticatedHadamardCoeff v π input first second (u,w) xz)‖ ^ 2 = _
    cases he : dx u <;> cases hf : dz w <;>
      simp [he, hf, X, Z, k, hadamardCoeff_weight]
  rw [Fintype.sum_prod_type]
  simp only [h]
  simp_rw [← Finset.mul_sum, hz, mul_comm (X _)]
  rw [← Finset.mul_sum, hx]
  norm_num

private abbrev FlatWord (v : ℕ) := Fin (3 * 7 ^ v) → ZMod 2

/-- The canonical flattening used by the Section 11 row chart is the same
physical register as the indexed trap-code block in the H instrument. -/
def flatTrapReport {v : ℕ} (r : Report v) : FlatWord v :=
  r ∘ (finProdFinEquiv : Positions v ≃ Fin (3 * 7 ^ v)).symm

def flatTrapPermutation {v : ℕ} (π : Equiv.Perm (Positions v)) : Equiv.Perm (Fin (3 * 7 ^ v)) :=
  let e : Positions v ≃ Fin (3 * 7 ^ v) := finProdFinEquiv
  (e.symm.trans π).trans e

private theorem flatTrapReport_dot {v : ℕ} (a b : Report v) :
    flatTrapReport a ⬝ᵥ flatTrapReport b = a ⬝ᵥ b :=
  Equiv.sum_comp (finProdFinEquiv : Positions v ≃ Fin (3 * 7 ^ v)).symm (fun i => a i * b i)

/-- The physical ciphertext vector used by the H primitive is exactly the
Section 11 encoding embedding and product Pauli pad on its selected block. -/
theorem encrypt_encodeWithTraps_flat {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (k : Pad (Positions v)) (ψ : Bool → Ref → ℂ) (raw : Report v) (r : Ref) :
    encrypt π k (encodeWithTraps v ψ) raw r =
      (Distillation.wordPadMatrix (flatTrapReport k.x,flatTrapReport k.z) *ᵥ
        (trapBlockEncodingMatrix v (flatTrapPermutation π) *ᵥ (fun b => ψ b r))) (flatTrapReport raw) := by
  rw [Distillation.wordPadMatrix_apply, trapBlockEncodingMatrix_apply]
  change sign (k.z ⬝ᵥ (raw + k.x)) * encodeWithTraps v ψ (rawZIndex π k raw) r =
    sign (flatTrapReport k.z ⬝ᵥ flatTrapReport (raw + k.x)) * _
  rw [flatTrapReport_dot]
  congr 1
  let e : Positions v ≃ Fin (3 * 7 ^ v) := finProdFinEquiv
  have h : Distillation.trapUnpermute (flatTrapPermutation π) (flatTrapReport (raw + k.x)) ∘
      (finProdFinEquiv : Positions v ≃ Fin (3 * 7 ^ v)) = rawZIndex π k raw := by
    funext i
    change (raw + k.x) (e.symm (e (π (e.symm (e i))))) = (raw + k.x) (π i)
    rw [e.symm_apply_apply, e.symm_apply_apply]
  change encodeWithTraps v ψ (rawZIndex π k raw) r = encodeWithTraps v (fun b (_ : Unit) => ψ b r)
    (Distillation.trapUnpermute (flatTrapPermutation π) (flatTrapReport (raw + k.x)) ∘ e) ()
  rw [h]
  rfl

/-- The encoded Hadamard magic pair, with its two actual input pads and shared
trap permutation. -/
noncomputable def encryptedHadamardResource (v : ℕ) (π : Equiv.Perm (Positions v))
    (first second : Pad (Positions v)) (a b : Report v) : ℂ :=
  encryptPair π first second (attachTrapsPair (steanePairAmplitude v
    (fun ij (_ : Unit) => Distillation.hadamardPair ij.1 ij.2))) a b ()

/-- The resource used by evaluation has exactly the plaintext amplitudes of
the physical pair produced by distillation, before its two pads. -/
theorem encryptedHadamardResource_from_distillation (v : ℕ) (π : Equiv.Perm (Positions v))
    (first second : Pad (Positions v)) (a b : Report v) :
    encryptedHadamardResource v π first second a b =
      encryptPair π first second
        (fun x y (_ : Unit) => Distillation.trapHadamardAmplitudes v
          (Distillation.pairJoin ![flatTrapReport x, flatTrapReport y])) a b () := by
  classical
  unfold encryptedHadamardResource
  congr 1
  funext x y r
  have hDataX : dataPart x = Distillation.trapBlock (flatTrapReport x) 0 := by
    funext i
    simp [dataPart, flatTrapReport, Distillation.trapBlock]
  have hDataY : dataPart y = Distillation.trapBlock (flatTrapReport y) 0 := by
    funext i
    simp [dataPart, flatTrapReport, Distillation.trapBlock]
  have hZeroX : zeroTraps x ↔ Distillation.trapBlock (flatTrapReport x) 1 = 0 := by
    rw [zeroTraps_iff]
    have h : zeroPart x = Distillation.trapBlock (flatTrapReport x) 1 := by
      funext i
      simp [zeroPart, flatTrapReport, Distillation.trapBlock]
    rw [h]
  have hZeroY : zeroTraps y ↔ Distillation.trapBlock (flatTrapReport y) 1 = 0 := by
    rw [zeroTraps_iff]
    have h : zeroPart y = Distillation.trapBlock (flatTrapReport y) 1 := by
      funext i
      simp [zeroPart, flatTrapReport, Distillation.trapBlock]
    rw [h]
  have hScale : plusTrapScale (Fin (7 ^ v)) = Distillation.plusTrapAmplitude (7 ^ v) := by
    simp [plusTrapScale, Distillation.plusTrapAmplitude]
  rw [Distillation.trapHadamardAmplitudes_eq_encoded]
  simp only [Distillation.pairBlock_pairJoin, Matrix.cons_val_zero, Matrix.cons_val_one, attachTrapsPair,
    steanePairAmplitude_apply, hDataX, hDataY, hZeroX, hZeroY, hScale, Distillation.framedTrapLogical]
  by_cases hx : Distillation.trapBlock (flatTrapReport x) 1 = 0
  · by_cases hy : Distillation.trapBlock (flatTrapReport y) 1 = 0
    · simp [hx, hy]
      ring
    · simp [hx, hy]
  · simp [hx]

private theorem hadamardMagicInput_factors {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (second : Pad (Positions v)) (ψ : Bool → Ref → ℂ)
    (i j : Bool) (c : Report v) (r : Ref) :
    hadamardMagicInput v π second ψ (i,j) (c,r) =
      ψ i r * encrypt π second (encodeWithTraps v (fun o (_ : Unit) => Distillation.hadamardPair j o)) c () := by
  rw [hadamardMagicInput_eq_pair]
  change encrypt π second (encodeWithTraps v (fun o (_ : Unit) => Distillation.hadamardPair j o * ψ i r)) c () = _
  simp only [mul_comm _ (ψ i r), encrypt_encoded_scale]

/-- The three-register Bell input in the evaluation formula is physically the
selected data ciphertext and a separate honest distilled H pair. The data
may already be entangled with every retained spectator. -/
theorem authenticatedHadamardInput_factors {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (input first second : Pad (Positions v))
    (ψ : Bool → Ref → ℂ) (a b c : Report v) (r : Ref) :
    encryptPair π input first (attachTrapsPair (steanePairAmplitude v (hadamardMagicInput v π second ψ))) a b (c,r) =
      encrypt π input (encodeWithTraps v ψ) a r * encryptedHadamardResource v π first second b c := by
  rw [encryptPair_attachTrapsPair]
  change encrypt π input (encodeWithTraps v (fun i (_ : Unit) =>
    encrypt π first (encodeWithTraps v (fun j (_ : Unit) => hadamardMagicInput v π second ψ (i,j) (c,r))) b ())) a () = _
  simp only [hadamardMagicInput_factors, encrypt_encoded_scale]
  unfold encryptedHadamardResource
  rw [encryptPair_attachTrapsPair]
  let μ := encrypt π first (encodeWithTraps v (fun j (_ : Unit) =>
    encrypt π second (encodeWithTraps v (fun o (_ : Unit) => Distillation.hadamardPair j o)) c ())) b ()
  change encrypt π input (encodeWithTraps v (fun i (_ : Unit) => ψ i r * μ)) a () =
    encrypt π input (encodeWithTraps v (fun i (_ : Unit) => ψ i r)) a () * μ
  simp only [mul_comm _ μ, encrypt_encoded_scale]

/-- The honest H branch is literally a transversal CNOT on the actual three
input ciphertexts, then the physical X and Z measurements on the two consumed
blocks. The second endpoint survives under its updated Pauli frame. -/
theorem authenticatedHadamardBranch_physical {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (input first second : Pad (Positions v)) (ψ : Bool → Ref → ℂ)
    (raw : Report v × Report v) (out : Report v) (r : Ref) :
    authenticatedHadamardBranch v π input first second ψ raw out r =
      fourier (fun a (br : Report v × Ref) => cnot (fun x y (sr : Report v × Ref) =>
        encrypt π input (encodeWithTraps v ψ) x sr.2 * encryptedHadamardResource v π first second y sr.1)
        a br.1 (out,br.2)) raw.1 (raw.2,r) := by
  unfold authenticatedHadamardBranch encryptedBell
  have h (a : Report v) (br : Report v × Ref) :
      cnot (encryptPair π input first (attachTrapsPair (steanePairAmplitude v (hadamardMagicInput v π second ψ))))
        a br.1 (out, br.2) = encrypt π input (encodeWithTraps v ψ) a br.2 *
          encryptedHadamardResource v π first second (br.1 + a) out :=
    authenticatedHadamardInput_factors v π input first second ψ a (br.1 + a) out br.2
  change fourier (fun a br => cnot (encryptPair π input first
    (attachTrapsPair (steanePairAmplitude v (hadamardMagicInput v π second ψ)))) a br.1 (out,br.2))
    raw.1 (raw.2,r) = fourier (fun a br => encrypt π input (encodeWithTraps v ψ) a br.2 *
      encryptedHadamardResource v π first second (br.1 + a) out) raw.1 (raw.2,r)
  simp only [h]

end QSampVerif.TrapCode
