import Theorems.Lem_QSampVerif_BellRawRecordUniform

set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix Classical

/-- Logical amplitude after a single prescribed Pauli-basis report. -/
noncomputable def MeasurementBasis.logicalRead {Ref : Type*} (B : MeasurementBasis)
    (ψ : Bool → Ref → ℂ) (b : Bool) (r : Ref) : ℂ :=
  match B with
  | .z => ψ b r
  | .x => ∑ j, hadamard b j * ψ j r

private noncomputable def MeasurementBasis.rawScale (B : MeasurementBasis) (v : ℕ)
    (p : Pad (Positions v)) (a : Report v) : ℂ :=
  match B with
  | .z => zBranchScale v p a
  | .x => xBranchScale v p a

private theorem MeasurementBasis.rawScale_norm_eq (B : MeasurementBasis) (v : ℕ)
    (p q : Pad (Positions v)) (a b : Report v) :
    ‖B.rawScale v p a‖ = ‖B.rawScale v q b‖ := by
  have h (x : ZMod 2) : ‖sign x‖ = 1 := by
    unfold sign
    split <;> simp
  cases B <;> simp only [MeasurementBasis.rawScale, zBranchScale, xBranchScale, norm_mul, h, one_mul]

private def MeasurementBasis.rawShift {v : ℕ} (B : MeasurementBasis) (a b : Report v) :
    Equiv.Perm (Pad (Positions v)) :=
  B.translateKeyEquiv ⟨a + b, a + b⟩

private theorem MeasurementBasis.rawShift_decode {v : ℕ} (B : MeasurementBasis)
    (π : Equiv.Perm (Positions v)) (a b : Report v) (p : Pad (Positions v)) :
    B.decode v π (B.rawShift a b p) a = B.decode v π p b := by
  have hf (u w z : Report v) : u + (z + (u + w)) = w + z := by
    have h : u + u = 0 := funext fun i => (show ∀ x : ZMod 2, x + x = 0 by decide) (u i)
    calc
      _ = (u + u) + (w + z) := by abel
      _ = _ := by rw [h, zero_add]
  cases B
  · unfold MeasurementBasis.decode decodeRawZ rawZIndex
    change (if zeroTraps ((a + (p.x + (a+b))) ∘ π) then
      strictDecZ (Steane.checks v) (dataPart ((a + (p.x + (a+b))) ∘ π)) else none) = _
    simp only [hf]
  · simp only [MeasurementBasis.decode, decodeRawX, rawXIndex, MeasurementBasis.rawShift,
      MeasurementBasis.translateKeyEquiv, Function.Involutive.toPerm, Equiv.coe_fn_mk,
      MeasurementBasis.translateKey, hf]
    by_cases h : plusPart ((b + p.z) ∘ π) = 0
    · rw [if_pos h]
      exact (if_pos h).symm
    · rw [if_neg h]
      exact (if_neg h).symm

private theorem MeasurementBasis.encodedRead {Ref : Type*} (B : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Positions v)) (p : Pad (Positions v)) (ψ : Bool → Ref → ℂ)
    (a : Report v) (b : Bool) (r : Ref) (h : B.decode v π p a = some b) :
    B.amplitude (encrypt π p (encodeWithTraps v ψ)) a r =
      B.rawScale v p a * B.logicalRead ψ b r := by
  cases B
  · simp only [MeasurementBasis.amplitude, MeasurementBasis.rawScale, MeasurementBasis.logicalRead]
    rw [decodeRawZ_branch]
    exact show (match decodeRawZ (strictDecZ (Steane.checks v)) π p a with
      | none => 0 | some b => zBranchScale v p a * ψ b r) = _ by
      change decodeRawZ _ _ _ _ = _ at h
      rw [h]
  · simp only [MeasurementBasis.amplitude, MeasurementBasis.rawScale, MeasurementBasis.logicalRead]
    rw [decodeRawX_branch]
    exact show (match decodeRawX (strictDecX (Steane.checks v)) π p a with
      | none => 0 | some b => xBranchScale v p a * ∑ d, hadamard b d * ψ d r) = _ by
      change decodeRawX _ _ _ _ = _ at h
      rw [h]

private theorem MeasurementBasis.decodedDensity_branch {Ref : Type*} (B : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Positions v)) (p : Pad (Positions v)) (ψ : Bool → Ref → ℂ)
    (a : Report v) (b : Bool) (r s : Ref) :
    B.decodedDensity v π p (encrypt π p (encodeWithTraps v ψ)) a b r s =
    if B.decode v π p a = some b then (↑(‖B.rawScale v p a‖ ^ 2) : ℂ) *
      (B.logicalRead ψ b r * star (B.logicalRead ψ b s)) else 0 := by
  unfold MeasurementBasis.decodedDensity
  split
  · rename_i h
    rw [B.encodedRead v π p ψ a b r h, B.encodedRead v π p ψ a b s h, star_mul]
    rw [show ∀ (a b c : ℂ), a * b * (star c * star a) = (a * star a) * (b * star c) by
      intros; ring]
    have hs := Complex.mul_conj (B.rawScale v p a)
    rw [← Complex.star_def] at hs
    rw [hs, Complex.normSq_eq_norm_sq]
  · rfl

/-- One prescribed Pauli-basis report with its consumed pad averaged. -/
noncomputable def MeasurementBasis.honestRawDensity {Ref : Type*} (B : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Positions v)) (ψ : Bool → Ref → ℂ)
    (a : Report v) (b : Bool) (r s : Ref) : ℂ :=
  (Fintype.card (Report v × Report v) : ℂ)⁻¹ * ∑ k : Report v × Report v,
    let p := padComponents (Positions v) k
    B.decodedDensity v π p (encrypt π p (encodeWithTraps v ψ)) a b r s

private theorem MeasurementBasis.honestRawDensity_eq {Ref : Type*} (B : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Positions v)) (ψ : Bool → Ref → ℂ) (a d : Report v)
    (b : Bool) (r s : Ref) :
    B.honestRawDensity v π ψ a b r s = B.honestRawDensity v π ψ d b r s := by
  let K := padComponents (Positions v)
  let E := K.trans ((B.rawShift a d).trans K.symm)
  let F (a : Report v) (k : Report v × Report v) :=
    B.decodedDensity v π (K k) (encrypt π (K k) (encodeWithTraps v ψ)) a b r s
  change _ * (∑ k, F a k) = _ * (∑ k, F d k)
  rw [← Equiv.sum_comp E (F a)]
  apply congrArg ((Fintype.card (Report v × Report v) : ℂ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro k _
  have hk : K (E k) = B.rawShift a d (K k) := by
    simp only [E, Equiv.trans_apply, Equiv.apply_symm_apply]
  dsimp only [F]
  rw [B.decodedDensity_branch, B.decodedDensity_branch, hk, B.rawShift_decode]
  rw [B.rawScale_norm_eq v _ (K k) a d]

private theorem MeasurementBasis.sum_decodedDensity {Ref : Type*} (B : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Positions v)) (p : Pad (Positions v)) (ψ : Bool → Ref → ℂ)
    (b : Bool) (r s : Ref) :
    (∑ a : Report v, B.decodedDensity v π p (encrypt π p (encodeWithTraps v ψ)) a b r s) =
      B.logicalRead ψ b r * star (B.logicalRead ψ b s) := by
  let D := B.decode v π p
  let A := B.amplitude (encrypt π p (encodeWithTraps v ψ))
  have h : reportDensity D A b r s = B.logicalRead ψ b r * star (B.logicalRead ψ b s) := by
    cases B
    · exact reportDensity_decodeRawZ v π p ψ b r s
    · exact reportDensity_decodeRawX v π p ψ b r s
  unfold reportDensity at h
  rw [Finset.sum_filter] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro a _
  unfold MeasurementBasis.decodedDensity
  by_cases ha : B.decode v π p a = some b <;> simp only [D, A, ha, if_true, if_false]

/-- The three direct injection readouts use this identity one at a time.
Each retained raw record has the same conditional mass for a fixed logical outcome
and surviving state, even with an arbitrary entangled reference. -/
theorem MeasurementBasis.honestRawDensity_uniform {Ref : Type*} (B : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Positions v)) (ψ : Bool → Ref → ℂ) (a : Report v) (b : Bool) (r s : Ref) :
    B.honestRawDensity v π ψ a b r s =
      (Fintype.card (Report v) : ℂ)⁻¹ * (B.logicalRead ψ b r * star (B.logicalRead ψ b s)) := by
  have hh : (∑ a : Report v, B.honestRawDensity v π ψ a b r s) =
      B.logicalRead ψ b r * star (B.logicalRead ψ b s) := by
    unfold MeasurementBasis.honestRawDensity
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [B.sum_decodedDensity, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (Fintype.card (Report v × Report v) : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  rw [← hh]
  exact uniformRawDensity _ a (fun d => B.honestRawDensity_eq v π ψ d a b r s)

/-- Fine-grained low-weight identity or rejection for a direct physical injection readout. -/
theorem MeasurementBasis.rawDensity_lowWeight_uniform {Ref : Type*} (B : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Positions v)) (e : Pad (Positions v)) (ψ : Bool → Ref → ℂ)
    (a : Report v) (b : Bool) (r s : Ref) (hLow : (B.flipSupport e).card < 3 ^ v) :
    ((Fintype.card (Report v × Report v) : ℂ)⁻¹ * ∑ k : Report v × Report v,
      let p := padComponents (Positions v) k
      B.decodedDensity v π p (encrypt (Equiv.refl _) e (encrypt π p (encodeWithTraps v ψ))) a b r s) =
    if B.undetectedFlip v π e then
      (Fintype.card (Report v) : ℂ)⁻¹ * (B.logicalRead ψ b r * star (B.logicalRead ψ b s))
    else 0 := by
  rw [B.sumDecodedDensity_lowWeight v π e ψ a b r s hLow]
  by_cases h : B.undetectedFlip v π e
  · rw [if_pos h, if_pos h]
    exact B.honestRawDensity_uniform v π ψ a b r s
  · simp [h]

end QSampVerif.TrapCode
