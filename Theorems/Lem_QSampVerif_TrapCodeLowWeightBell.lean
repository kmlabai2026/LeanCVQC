import Theorems.Lem_QSampVerif_TrapCodeLowWeight
import Theorems.Lem_QSampVerif_EncryptedBellComposition

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix Classical

/-- The affine update of two pads for the physical Bell CNOT is a permutation. -/
def cnotPadEquiv (ι : Type*) : Equiv.Perm (Pad ι × Pad ι) :=
  Function.Involutive.toPerm (fun pq => cnotPadUpdate pq.1 pq.2) (by
    intro pq
    rcases pq with ⟨⟨a,b⟩,⟨x,z⟩⟩
    have h (y : BinaryWord ι) : y + y = 0 :=
      funext fun i => (show ∀ t : ZMod 2, t + t = 0 by decide) (y i)
    simp [cnotPadUpdate, add_assoc, h])

/-- Physical X and Z readout on the two packets after their Bell CNOT. -/
noncomputable def measureXZ {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (φ : BinaryWord ι → BinaryWord ι → Ref → ℂ) (a b : BinaryWord ι) (r : Ref) : ℂ :=
  fourier (fun x t => φ x b t) a r

private theorem encrypt_scale {ι Ref : Type*} [Fintype ι] (π : Equiv.Perm ι) (p : Pad ι)
    (s : ℂ) (φ : BinaryWord ι → Ref → ℂ) :
    encrypt π p (fun x r => s * φ x r) = fun x r => s * encrypt π p φ x r := by
  funext x r
  simp only [encrypt]
  ring

private theorem fourier_scale {ι Ref : Type*} [Fintype ι] [DecidableEq ι] (s : ℂ)
    (φ : BinaryWord ι → Ref → ℂ) (x : BinaryWord ι) (r : Ref) :
    fourier (fun y t => s * φ y t) x r = s * fourier φ x r := by
  simp only [fourier, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Both Bell records are kept. Their Pauli labels translate exactly the two consumed
pads while preserving every reference amplitude up to the product of unit phases. -/
theorem measureXZ_translateKeys {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (π : Equiv.Perm ι) (p q e f : Pad ι) (φ : BinaryWord ι → BinaryWord ι → Ref → ℂ)
    (a b : BinaryWord ι) (r : Ref) :
    measureXZ (encryptPair (Equiv.refl _) e f (encryptPair π p q φ)) a b r =
      (MeasurementBasis.x.reportPhase e p a * MeasurementBasis.z.reportPhase f q b) *
        measureXZ (encryptPair π (MeasurementBasis.x.translateKey e p)
          (MeasurementBasis.z.translateKey f q) φ) a b r := by
  let q' := MeasurementBasis.z.translateKey f q
  let p' := MeasurementBasis.x.translateKey e p
  let z₁ := MeasurementBasis.x.reportPhase e p a
  let z₂ := MeasurementBasis.z.reportPhase f q b
  let ξ := fun x t => encrypt (Equiv.refl _) f (encrypt π q (φ x)) b t
  let η := fun x t => encrypt π q' (φ x) b t
  have hNested : (fun x t => encryptPair (Equiv.refl _) e f (encryptPair π p q φ) x b t) =
      encrypt (Equiv.refl _) e (encrypt π p ξ) := by
    funext x t
    simp only [ξ, encrypt, encryptPair, rawZIndex, sign_add, Equiv.coe_refl, Function.comp_id]
    ring
  have hZ : ξ = fun x t => z₂ * η x t := by
    funext x t
    exact MeasurementBasis.z.amplitude_translateKey π f q (φ x) b t
  have hX : fourier (encrypt (Equiv.refl _) e (encrypt π p η)) a r =
      z₁ * fourier (encrypt π p' η) a r :=
    MeasurementBasis.x.amplitude_translateKey π e p η a r
  have hFlat : encrypt π p' η = fun x t => encryptPair π p' q' φ x b t := by
    funext x t
    simp only [η, encrypt, encryptPair, sign_add]
    ring
  unfold measureXZ
  rw [hNested, hZ, encrypt_scale, encrypt_scale, fourier_scale, hX, hFlat]
  ring

/-- Match the two actual decoders to the corrected raw Bell record. -/
noncomputable def decodeXZ (v : ℕ) (π : Equiv.Perm (Positions v)) (p q : Pad (Positions v))
    (raw : Report v × Report v) : Option (Bool × Bool) :=
  decodeBoth (MeasurementBasis.x.decode v π p) (MeasurementBasis.z.decode v π q) raw

private theorem decodeXZ_correctedBell (v : ℕ) (π : Equiv.Perm (Positions v)) (p q : Pad (Positions v))
    (raw : Report v × Report v) :
    decodeBell v π p q raw =
      decodeXZ v π (cnotPadUpdate p q).1 (cnotPadUpdate p q).2 raw := by
  unfold decodeBell decodeXZ decodeBoth MeasurementBasis.decode
  dsimp only
  cases decodeRawX (strictDecX (Steane.checks v)) π (cnotPadUpdate p q).1 raw.1 <;>
    cases decodeRawZ (strictDecZ (Steane.checks v)) π (cnotPadUpdate p q).2 raw.2 <;> rfl

private theorem decodeXZ_some (v : ℕ) (π : Equiv.Perm (Positions v)) (p q : Pad (Positions v))
    (raw : Report v × Report v) (b : Bool × Bool) :
    decodeXZ v π p q raw = some b ↔ MeasurementBasis.x.decode v π p raw.1 = some b.1 ∧
      MeasurementBasis.z.decode v π q raw.2 = some b.2 := by
  rcases b with ⟨x,z⟩
  unfold decodeXZ decodeBoth
  cases MeasurementBasis.x.decode v π p raw.1 <;>
    cases MeasurementBasis.z.decode v π q raw.2 <;> simp

private theorem measureXZ_encoded_zero {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (ψ : Bool × Bool → Ref → ℂ) (raw : Report v × Report v) (r : Ref)
    (h : decodeXZ v π p q raw = none) :
    measureXZ (encodedPair v π p q ψ) raw.1 raw.2 r = 0 := by
  let ks := cnotPadUpdate p q
  have hk : cnotPadUpdate ks.1 ks.2 = (p,q) := (cnotPadEquiv (Positions v)).symm_apply_apply (p,q)
  let ψ' : Bool × Bool → Ref → ℂ := fun a t => ψ (a.1, xor a.1 a.2) t
  have hDecode : decodeBell v π ks.1 ks.2 raw = none := by rw [decodeXZ_correctedBell, hk, h]
  have hCircuit : encryptedBell v π ks.1 ks.2 ψ' raw r =
      measureXZ (encodedPair v π p q ψ) raw.1 raw.2 r := by
    unfold encryptedBell measureXZ fourier
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    dsimp only
    rw [homomorphicCNOT_encoded, hk]
    have hx (a b : Bool) : xor a (xor a b) = b := by cases a <;> cases b <;> rfl
    simp only [ψ', hx, encodedPair]
  rw [← hCircuit, encryptedBell_branch, hDecode]

/-- Identity/erasure normal form for the two actual post-CNOT measurements. It keeps both
raw records and the remaining reference and jointly translates the two consumed keys. -/
theorem lowWeightBell_rawDensity {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q e f : Pad (Positions v)) (ψ : Bool × Bool → Ref → ℂ)
    (raw : Report v × Report v) (b : Bool × Bool) (r s : Ref)
    (he : (MeasurementBasis.x.flipSupport e).card < 3 ^ v)
    (hf : (MeasurementBasis.z.flipSupport f).card < 3 ^ v) :
    let attacked := measureXZ (encryptPair (Equiv.refl _) e f (encodedPair v π p q ψ)) raw.1 raw.2
    let p' := MeasurementBasis.x.translateKey e p
    let q' := MeasurementBasis.z.translateKey f q
    let honest := measureXZ (encodedPair v π p' q' ψ) raw.1 raw.2
    (if decodeXZ v π p q raw = some b then attacked r * star (attacked s) else 0) =
      if (MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f) ∧
        decodeXZ v π p' q' raw = some b then honest r * star (honest s) else 0 := by
  dsimp only
  let p' := MeasurementBasis.x.translateKey e p
  let q' := MeasurementBasis.z.translateKey f q
  let z₁ := MeasurementBasis.x.reportPhase e p raw.1
  let z₂ := MeasurementBasis.z.reportPhase f q raw.2
  let z := z₁ * z₂
  let honest := measureXZ (encodedPair v π p' q' ψ) raw.1 raw.2
  have hU : z * star z = 1 := by
    rw [show z = z₁ * z₂ from rfl, star_mul]
    calc
      _ = (z₁ * star z₁) * (z₂ * star z₂) := by ring
      _ = _ := by rw [MeasurementBasis.x.reportPhase_unit, MeasurementBasis.z.reportPhase_unit, one_mul]
  have hA (t : Ref) : measureXZ (encryptPair (Equiv.refl _) e f (encodedPair v π p q ψ)) raw.1 raw.2 t =
      z * honest t := measureXZ_translateKeys π p q e f (attachTrapsPair (steanePairAmplitude v ψ)) raw.1 raw.2 t
  have hR : (z * honest r) * star (z * honest s) = honest r * star (honest s) := by
    rw [star_mul]
    calc
      _ = (z * star z) * (honest r * star (honest s)) := by ring
      _ = _ := by rw [hU, one_mul]
  rw [hA r, hA s, hR]
  cases h : decodeXZ v π p' q' raw with
  | none =>
    have hz : honest r = 0 := measureXZ_encoded_zero v π p' q' ψ raw r h
    simp [hz]
  | some t =>
    obtain ⟨hx,hz⟩ := (decodeXZ_some v π p' q' raw t).mp h
    have hx' := MeasurementBasis.x.decode_lowWeight π e p raw.1 t.1 he hx
    have hz' := MeasurementBasis.z.decode_lowWeight π f q raw.2 t.2 hf hz
    by_cases ex : MeasurementBasis.x.undetectedFlip v π e <;>
      by_cases ez : MeasurementBasis.z.undetectedFlip v π f <;>
      simp [decodeXZ_some, hx', hz', ex, ez, Prod.ext_iff, honest, p', q']

/-- Translate the two consumed keys in the original pre-CNOT key table. -/
def bellRekeyEquiv {ι : Type*} (e f : Pad ι) : Equiv.Perm (Pad ι × Pad ι) :=
  (cnotPadEquiv ι).trans
    (((MeasurementBasis.x.translateKeyEquiv e).prodCongr (MeasurementBasis.z.translateKeyEquiv f)).trans
      (cnotPadEquiv ι).symm)

private theorem cnotPadUpdate_bellRekey {ι : Type*} (e f p q : Pad ι) :
    let K := bellRekeyEquiv e f (p,q)
    cnotPadUpdate K.1 K.2 =
      (MeasurementBasis.x.translateKey e (cnotPadUpdate p q).1,
       MeasurementBasis.z.translateKey f (cnotPadUpdate p q).2) := by
  change (cnotPadEquiv ι) ((cnotPadEquiv ι).symm
      (MeasurementBasis.x.translateKey e (cnotPadUpdate p q).1,
       MeasurementBasis.z.translateKey f (cnotPadUpdate p q).2)) = _
  exact Equiv.apply_symm_apply _ _

private theorem encryptedBell_eq_postCnot {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (p q : Pad (Positions v)) (ψ : Bool × Bool → Ref → ℂ)
    (raw : Report v × Report v) (r : Ref) :
    encryptedBell v π p q ψ raw r =
      measureXZ (encodedPair v π (cnotPadUpdate p q).1 (cnotPadUpdate p q).2
        (fun ij t => ψ (ij.1, xor ij.1 ij.2) t)) raw.1 raw.2 r := by
  unfold encryptedBell measureXZ fourier
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  dsimp only
  rw [homomorphicCNOT_encoded]
  rfl

/-- Actual physical encrypted Bell branch when fixed Pauli errors occur just before
the two prescribed measurements. -/
noncomputable def attackedEncryptedBell {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q e f : Pad (Positions v)) (ψ : Bool × Bool → Ref → ℂ)
    (raw : Report v × Report v) (r : Ref) : ℂ :=
  measureXZ (encryptPair (Equiv.refl _) e f (cnot (encodedPair v π p q ψ))) raw.1 raw.2 r

/-- Exact attacked Bell branch, including both raw records, with the translated
pre-CNOT pads and the original decoded logical result. Applies in particular to
Hadamard teleportation with the third ciphertext in the reference. -/
theorem attackedEncryptedBell_rawDensity {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q e f : Pad (Positions v)) (ψ : Bool × Bool → Ref → ℂ)
    (raw : Report v × Report v) (b : Bool × Bool) (r s : Ref)
    (he : (MeasurementBasis.x.flipSupport e).card < 3 ^ v)
    (hf : (MeasurementBasis.z.flipSupport f).card < 3 ^ v) :
    (if decodeBell v π p q raw = some b then attackedEncryptedBell v π p q e f ψ raw r *
      star (attackedEncryptedBell v π p q e f ψ raw s) else 0) =
    let K := bellRekeyEquiv e f (p,q)
    if (MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f) ∧
      decodeBell v π K.1 K.2 raw = some b then
        encryptedBell v π K.1 K.2 ψ raw r * star (encryptedBell v π K.1 K.2 ψ raw s) else 0 := by
  dsimp only
  have hc : cnot (encodedPair v π p q ψ) =
      encodedPair v π (cnotPadUpdate p q).1 (cnotPadUpdate p q).2 (fun ij t => ψ (ij.1, xor ij.1 ij.2) t) := by
    funext a b t
    exact homomorphicCNOT_encoded v π p q ψ a b t
  unfold attackedEncryptedBell
  rw [hc, decodeXZ_correctedBell, decodeXZ_correctedBell,
    encryptedBell_eq_postCnot, encryptedBell_eq_postCnot, cnotPadUpdate_bellRekey]
  exact lowWeightBell_rawDensity v π _ _ e f _ raw b r s he hf

-- Both ciphertext errors are expressed in the output coordinates of the physical CNOT.
/-- Before selecting records, the attacked physical Bell circuit equals the honest one
under the two translated consumed keys, with an explicit unit phase. -/
theorem attackedEncryptedBell_translateKeys {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (p q e f : Pad (Positions v))
    (ψ : Bool × Bool → Ref → ℂ) (raw : Report v × Report v) (r : Ref) :
    let K := bellRekeyEquiv e f (p,q)
    let keys := cnotPadUpdate p q
    attackedEncryptedBell v π p q e f ψ raw r =
      (MeasurementBasis.x.reportPhase e keys.1 raw.1 *
       MeasurementBasis.z.reportPhase f keys.2 raw.2) * encryptedBell v π K.1 K.2 ψ raw r := by
  dsimp only
  have hc : cnot (encodedPair v π p q ψ) =
      encodedPair v π (cnotPadUpdate p q).1 (cnotPadUpdate p q).2 (fun ij t => ψ (ij.1, xor ij.1 ij.2) t) := by
    funext a b t
    exact homomorphicCNOT_encoded v π p q ψ a b t
  unfold attackedEncryptedBell
  rw [hc, encryptedBell_eq_postCnot, cnotPadUpdate_bellRekey]
  exact measureXZ_translateKeys π _ _ e f _ raw.1 raw.2 r

/-- Retaining an originally accepted report is incompatible with a
checked trap hit under either of the exact translated Bell keys. -/
theorem decodeBell_translate_trap_zero (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q e f : Pad (Positions v)) (raw : Report v × Report v) (b : Bool × Bool)
    (h : decodeBell v π p q raw = some b)
    (hTrap : ¬ (MeasurementBasis.x.flipSupport e).map π.symm.toEmbedding ⊆ MeasurementBasis.x.unchecked ∨
      ¬ (MeasurementBasis.z.flipSupport f).map π.symm.toEmbedding ⊆ MeasurementBasis.z.unchecked) :
    let K := bellRekeyEquiv e f (p,q)
    decodeBell v π K.1 K.2 raw = none := by
  rw [decodeXZ_correctedBell,decodeXZ_some] at h
  dsimp only
  rw [decodeXZ_correctedBell,cnotPadUpdate_bellRekey]
  cases hTrap with
  | inl hx =>
    have hz := MeasurementBasis.x.decode_translate_trap_zero π e (cnotPadUpdate p q).1 raw.1 b.1 h.1 hx
    simp only [decodeXZ,decodeBoth,hz]
  | inr hz =>
    have hx := MeasurementBasis.z.decode_translate_trap_zero π f (cnotPadUpdate p q).2 raw.2 b.2 h.2 hz
    unfold decodeXZ decodeBoth
    rw [hx]
    cases MeasurementBasis.x.decode v π (MeasurementBasis.x.translateKey e (cnotPadUpdate p q).1) raw.1 <;> rfl

/-- Low-weight checks preserve the honest Bell label whenever they accept. Their joint
decision depends only on the fixed physical flips and the common permutation. -/
theorem decodeBell_lowWeight_rekey (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q e f : Pad (Positions v)) (raw : Report v × Report v) (b : Bool × Bool)
    (he : (MeasurementBasis.x.flipSupport e).card < 3 ^ v)
    (hf : (MeasurementBasis.z.flipSupport f).card < 3 ^ v)
    (h : decodeBell v π (bellRekeyEquiv e f (p,q)).1 (bellRekeyEquiv e f (p,q)).2 raw = some b) :
    decodeBell v π p q raw =
      if MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f then some b else none := by
  rw [decodeXZ_correctedBell, cnotPadUpdate_bellRekey, decodeXZ_some] at h
  have hx := MeasurementBasis.x.decode_lowWeight π e (cnotPadUpdate p q).1 raw.1 b.1 he h.1
  have hz := MeasurementBasis.z.decode_lowWeight π f (cnotPadUpdate p q).2 raw.2 b.2 hf h.2
  rw [decodeXZ_correctedBell]
  unfold decodeXZ decodeBoth
  rw [hx, hz]
  by_cases hd₁ : MeasurementBasis.x.undetectedFlip v π e <;>
    by_cases hd₂ : MeasurementBasis.z.undetectedFlip v π f <;> simp [hd₁, hd₂]

/-- Mark the live part of a complete encrypted Bell record. -/
noncomputable def checkedBellDensity {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (raw : Report v × Report v) (b : Bool × Bool)
    (F : Ref → ℂ) (r s : Ref) : ℂ :=
  if decodeBell v π p q raw = some b then F r * star (F s) else 0

private theorem sum_rekey_if {A M : Type*} [Fintype A] [AddCommMonoid M]
    (f g : A → M) (e : Equiv.Perm A) (pass : Prop) [Decidable pass]
    (h : ∀ a, f a = if pass then g (e a) else 0) :
    (∑ a, f a) = if pass then ∑ a, g a else 0 := by
  by_cases hp : pass
  · simp only [h, hp, if_true]
    exact Equiv.sum_comp e g
  · simp [h, hp]

/-- The paired consumed pads can be averaged away without changing any public raw
record, any accepted logical controls, or the retained output density. -/
theorem sumAttackedEncryptedBell_rawDensity {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (e f : Pad (Positions v)) (ψ : Bool × Bool → Ref → ℂ)
    (raw : Report v × Report v) (b : Bool × Bool) (r s : Ref)
    (he : (MeasurementBasis.x.flipSupport e).card < 3 ^ v)
    (hf : (MeasurementBasis.z.flipSupport f).card < 3 ^ v) :
    let I := padComponents (Positions v)
    (∑ w : ((Report v × Report v) × (Report v × Report v)),
      let p := I w.1
      let q := I w.2
      checkedBellDensity v π p q raw b (attackedEncryptedBell v π p q e f ψ raw) r s) =
    if MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f then
      ∑ w : ((Report v × Report v) × (Report v × Report v)),
        let p := I w.1
        let q := I w.2
        checkedBellDensity v π p q raw b (encryptedBell v π p q ψ raw) r s
    else 0 := by
  dsimp only
  let I := padComponents (Positions v)
  let P := I.prodCongr I
  let J := bellRekeyEquiv e f
  let z (pq : Pad (Positions v) × Pad (Positions v)) :=
    checkedBellDensity v π pq.1 pq.2 raw b (encryptedBell v π pq.1 pq.2 ψ raw) r s
  let Ok := MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f
  have h (pq : Pad (Positions v) × Pad (Positions v)) :
      checkedBellDensity v π pq.1 pq.2 raw b (attackedEncryptedBell v π pq.1 pq.2 e f ψ raw) r s =
      if Ok then z (J pq) else 0 := by
    dsimp only [z, checkedBellDensity]
    rw [attackedEncryptedBell_rawDensity v π pq.1 pq.2 e f ψ raw b r s he hf]
    by_cases h : Ok <;> simp only [J, Prod.eta, Ok, h, true_and, false_and, if_true, if_false]
  let g (w : (Report v × Report v) × (Report v × Report v)) := z (P w)
  let e' := P.trans (J.trans P.symm)
  have hCompose (w : (Report v × Report v) × (Report v × Report v)) :
      g (e' w) = z (J (P w)) := by
    simp only [g, e', Equiv.trans_apply, Equiv.apply_symm_apply]
  let F (w : (Report v × Report v) × (Report v × Report v)) :=
    checkedBellDensity v π (I w.1) (I w.2) raw b (attackedEncryptedBell v π (I w.1) (I w.2) e f ψ raw) r s
  have hp (w) : F w = if Ok then g (e' w) else 0 := by
    rw [hCompose]
    exact h (P w)
  have hs := sum_rekey_if F g e' Ok hp
  by_cases hdet : Ok
  · rw [if_pos hdet] at hs
    rw [if_pos (show MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f from hdet)]
    exact hs
  · rw [if_neg hdet] at hs
    rw [if_neg (show ¬(MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f) from hdet)]
    exact hs

end QSampVerif.TrapCode
