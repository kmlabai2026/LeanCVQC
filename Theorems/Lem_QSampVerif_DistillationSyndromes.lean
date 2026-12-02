import Definitions.QSampVerif_PauliBinary

set_option autoImplicit false

namespace QSampVerif.Distillation

open QAlgorithms

/-- A fault label supported on a single one of the four input copies. -/
def oneCopy {A : Type*} [Zero A] (i : Fin 4) (p : A) : Fin 4 → A :=
  fun j => if j = i then p else 0

/-- The bit-flip row of the propagation table acting on whole binary words. -/
def propagateXLabels {A : Type*} [Add A] (x : Fin 4 → A) : Fin 4 → A :=
  ![x 0 + x 2, x 1 + x 0, x 2, x 3 + x 2]

/-- The phase-flip row of the propagation table acting on whole binary words. -/
def propagateZLabels {A : Type*} [Add A] (z : Fin 4 → A) : Fin 4 → A :=
  ![z 0 + z 1, z 1, (z 0 + z 1) + (z 2 + z 3), z 3]

/-- Replacement X and Z labels obtained from the fixed Paulis on measured copies. -/
def replacementLabels {A : Type*} [Zero A] (i : Fin 4) (qx qz : Fin 4 → A) : A × A :=
  (![qx 1, 0, qx 3, 0] i, ![qz 2, qz 2, 0, 0] i)

/-- The three accepting checks make the propagated survivor and the replacement differ
only by labels in the respective X and Z stabilizer groups. -/
theorem oneBad_labels_mod_stabilizers {A : Type*} [AddGroup A] (sx sz : AddSubgroup A)
    (i : Fin 4) (x z : A) (qx qz : Fin 4 → A)
    (h₁ : propagateXLabels (oneCopy i x) 1 + qx 1 ∈ sx)
    (h₂ : propagateZLabels (oneCopy i z) 2 + qz 2 ∈ sz)
    (h₃ : propagateXLabels (oneCopy i x) 3 + qx 3 ∈ sx) :
    propagateXLabels (oneCopy i x) 0 + (replacementLabels i qx qz).1 ∈ sx ∧
    propagateZLabels (oneCopy i z) 0 + (replacementLabels i qx qz).2 ∈ sz := by
  fin_cases i <;> simp [oneCopy, propagateXLabels, propagateZLabels, replacementLabels] at h₁ h₂ h₃ ⊢
  · exact ⟨h₁, h₂⟩
  · exact h₂
  · exact h₃

private theorem cssWord_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  funext i
  change x i + x i = 0
  exact (by decide : ∀ a : ZMod 2, a + a = 0) (x i)

/-- Uniform superposition over a binary shift stabilizer space, up to an overall scale. -/
noncomputable def cssAmplitudes {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2)) (scale : ℂ) : (Fin n → ZMod 2) → ℂ := by
  classical
  exact fun x => if x ∈ V then scale else 0

/-- X-label shift and Z-label character of a CSS state in binary basis coordinates. -/
noncomputable def cssWithPauli {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2)) (scale : ℂ)
    (a z : Fin n → ZMod 2) : (Fin n → ZMod 2) → ℂ :=
  fun x => PauliBinary.sign (z ⬝ᵥ (x + a)) * cssAmplitudes V scale (x + a)

/-- Stabilizer-equivalent corrections produce the same CSS pure state up to one phase. -/
theorem cssWithPauli_eq_of_labels_mod_stabilizers {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2))
    (scale : ℂ) (a b z w : Fin n → ZMod 2)
    (hShift : a + b ∈ V) (hPhase : ∀ v ∈ V, (z + w) ⬝ᵥ v = 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ cssWithPauli V scale a z = c • cssWithPauli V scale b w := by
  refine ⟨PauliBinary.sign (z ⬝ᵥ (a + b)), ?_, ?_⟩
  · obtain h | h := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (z ⬝ᵥ (a + b))
    all_goals simp [h]
  · funext x
    have hTranslate : x + a = x + b + (a + b) := by
      calc
        _ = (x + a) + 0 := by rw [add_zero]
        _ = (x + a) + (b + b) := by rw [cssWord_add_self]
        _ = _ := by abel
    have he : x + a ∈ V ↔ x + b ∈ V := by
      rw [hTranslate]
      exact V.add_mem_cancel_right hShift
    by_cases hx : x + b ∈ V
    · have hp := hPhase (x + b) hx
      rw [add_dotProduct] at hp
      have hEq : z ⬝ᵥ (x + b) = w ⬝ᵥ (x + b) := by
        exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ hp
      simp only [cssWithPauli, cssAmplitudes, if_pos hx, if_pos (he.mpr hx), Pi.smul_apply, smul_eq_mul]
      rw [hTranslate, dotProduct_add, hEq, PauliBinary.sign_add]
      ring
    · simp only [cssWithPauli, cssAmplitudes, if_neg hx, if_neg (fun h => hx (he.mp h)), mul_zero,
        Pi.smul_apply, smul_zero]

/-- The Z-label stabilizers of a binary CSS uniform state. -/
def cssPhaseStabilizers {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2)) : AddSubgroup (Fin n → ZMod 2) where
  carrier := {z | ∀ v ∈ V, z ⬝ᵥ v = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb v hv
    exact (add_dotProduct a b v).trans (by simp [ha v hv, hb v hv])
  neg_mem' := by
    intro a ha v hv
    exact (neg_dotProduct a v).trans (by simp [ha v hv])

/-- The computational-basis check projects onto the support defined by the Z checks. -/
noncomputable def cssCheckZ {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2))
    (ψ : (Fin n → ZMod 2) → ℂ) : (Fin n → ZMod 2) → ℂ := by
  classical
  exact fun x => if x ∈ V then ψ x else 0

/-- The complementary-basis check projects onto the joint +1 subspace of the X shifts.
It is the average of the shifts over the binary X stabilizer group. -/
noncomputable def cssCheckX {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2))
    (ψ : (Fin n → ZMod 2) → ℂ) : (Fin n → ZMod 2) → ℂ := by
  classical
  exact fun x => (∑ v : V, ψ (x + v.val)) / Fintype.card V

open scoped Classical in
theorem cssCheckZ_withPauli {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2)) (s : ℂ)
    (a z : Fin n → ZMod 2) :
    cssCheckZ V (cssWithPauli V s a z) = if a ∈ V then cssWithPauli V s a z else 0 := by
  classical
  funext x
  by_cases ha : a ∈ V
  · rw [if_pos ha]
    have h : x + a ∈ V ↔ x ∈ V := V.add_mem_cancel_right ha
    by_cases hx : x ∈ V
    · simp [cssCheckZ, hx]
    · simp [cssCheckZ, cssWithPauli, cssAmplitudes, hx, h]
  · rw [if_neg ha]
    by_cases hx : x ∈ V
    · have h : x + a ∉ V := fun h => ha ((V.add_mem_cancel_left hx).mp h)
      simp [cssCheckZ, cssWithPauli, cssAmplitudes, hx, h]
    · simp [cssCheckZ, hx]

private theorem cssWithPauli_translate {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2)) (s : ℂ)
    (a z x v : Fin n → ZMod 2) (hv : v ∈ V) :
    cssWithPauli V s a z (x + v) =
      PauliBinary.sign (z ⬝ᵥ v) * cssWithPauli V s a z x := by
  classical
  have he : x + v + a = x + a + v := by abel
  have hm : x + a + v ∈ V ↔ x + a ∈ V := V.add_mem_cancel_right hv
  have hA : cssAmplitudes V s (x + a + v) = cssAmplitudes V s (x + a) := by
    unfold cssAmplitudes
    exact if_congr hm rfl rfl
  unfold cssWithPauli
  rw [he, hA, dotProduct_add, PauliBinary.sign_add]
  ring

open scoped Classical in
theorem cssCheckX_withPauli {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2)) (s : ℂ)
    (a z : Fin n → ZMod 2) :
    cssCheckX V (cssWithPauli V s a z) =
      if z ∈ cssPhaseStabilizers V then cssWithPauli V s a z else 0 := by
  classical
  funext x
  by_cases hz : z ∈ cssPhaseStabilizers V
  · rw [if_pos hz]
    change ∀ v ∈ V, z ⬝ᵥ v = 0 at hz
    simp only [cssCheckX, cssWithPauli_translate V s a z x _ (Subtype.property _),
      hz _ (Subtype.property _), PauliBinary.sign_zero, one_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have hCard : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
  · rw [if_neg hz]
    change ¬ ∀ v ∈ V, z ⬝ᵥ v = 0 at hz
    push Not at hz
    obtain ⟨v, hv, hzv⟩ := hz
    let vV : V := ⟨v, hv⟩
    let f : V → ℂ := fun u => cssWithPauli V s a z (x + u.val)
    have hSign : PauliBinary.sign (z ⬝ᵥ v) = -1 := by simp [PauliBinary.sign, hzv]
    have hShift (u : V) : f (u + vV) = -f u := by
      change cssWithPauli V s a z (x + (u.val + v)) = -cssWithPauli V s a z (x + u.val)
      rw [← add_assoc, cssWithPauli_translate _ _ _ _ _ _ hv, hSign, neg_one_mul]
    have he : (∑ u : V, f (u + vV)) = ∑ u : V, f u :=
      Fintype.sum_equiv (Equiv.addRight vV) _ _ (fun _ => rfl)
    simp_rw [hShift, Finset.sum_neg_distrib] at he
    change (∑ u : V, f u) / (Fintype.card V : ℂ) = 0
    have hZero : (∑ u : V, f u) = 0 := by linear_combination (-1 / 2 : ℂ) * he
    rw [hZero, zero_div]

/-- One fixed-Pauli accepted component, split into the kept and measured registers. -/
noncomputable def cssOneBadComponent {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2)) (s : ℂ)
    (i : Fin 4) (x z : Fin n → ZMod 2) (qx qz : Fin 4 → Fin n → ZMod 2)
    (u : Fin n → ZMod 2) (v : Fin 3 → Fin n → ZMod 2) : ℂ :=
  let ax := propagateXLabels (oneCopy i x)
  let az := propagateZLabels (oneCopy i z)
  let keep := cssWithPauli V s (ax 0) (az 0)
  let m₁ := cssCheckZ V (cssWithPauli V s (ax 1 + qx 1) (az 1 + qz 1))
  let m₂ := cssCheckX V (cssWithPauli V s (ax 2 + qx 2) (az 2 + qz 2))
  let m₃ := cssCheckZ V (cssWithPauli V s (ax 3 + qx 3) (az 3 + qz 3))
  keep u * m₁ (v 0) * m₂ (v 1) * m₃ (v 2)

/-- With at most one Pauli-faulty copy, the three CSS checks either kill the whole
component, or permit replacement of the survivor by the fixed measured-Pauli byproduct.
The component is written in the common CSS basis after CNOT propagation. -/
theorem cssOneBad_accepted_survivor {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2)) (s : ℂ)
    (i : Fin 4) (x z : Fin n → ZMod 2) (qx qz : Fin 4 → Fin n → ZMod 2) :
    let r := replacementLabels i qx qz
    ∃ measured : (Fin 3 → Fin n → ZMod 2) → ℂ, ∀ u v,
      cssOneBadComponent V s i x z qx qz u v = cssWithPauli V s r.1 r.2 u * measured v := by
  classical
  let ax := propagateXLabels (oneCopy i x)
  let az := propagateZLabels (oneCopy i z)
  let r := replacementLabels i qx qz
  dsimp only
  change ∃ measured : (Fin 3 → Fin n → ZMod 2) → ℂ, ∀ u v,
    cssWithPauli V s (ax 0) (az 0) u * cssCheckZ V (cssWithPauli V s (ax 1 + qx 1) (az 1 + qz 1)) (v 0) *
      cssCheckX V (cssWithPauli V s (ax 2 + qx 2) (az 2 + qz 2)) (v 1) *
      cssCheckZ V (cssWithPauli V s (ax 3 + qx 3) (az 3 + qz 3)) (v 2) =
      cssWithPauli V s r.1 r.2 u * measured v
  by_cases h₁ : ax 1 + qx 1 ∈ V
  · by_cases h₂ : az 2 + qz 2 ∈ cssPhaseStabilizers V
    · by_cases h₃ : ax 3 + qx 3 ∈ V
      · obtain ⟨hx, hz⟩ := oneBad_labels_mod_stabilizers V (cssPhaseStabilizers V) i x z qx qz h₁ h₂ h₃
        obtain ⟨c, _, he⟩ := cssWithPauli_eq_of_labels_mod_stabilizers V s _ _ _ _ hx hz
        change cssWithPauli V s (ax 0) (az 0) = c • cssWithPauli V s r.1 r.2 at he
        refine ⟨fun v => c * cssWithPauli V s (ax 1 + qx 1) (az 1 + qz 1) (v 0) *
          cssWithPauli V s (ax 2 + qx 2) (az 2 + qz 2) (v 1) *
          cssWithPauli V s (ax 3 + qx 3) (az 3 + qz 3) (v 2), ?_⟩
        intro u v
        simp only [cssCheckZ_withPauli, cssCheckX_withPauli, if_pos h₁, if_pos h₂, if_pos h₃, he,
          Pi.smul_apply, smul_eq_mul]
        ring
      · exact ⟨0, fun u v => by simp [cssCheckZ_withPauli, if_neg h₃]⟩
    · exact ⟨0, fun u v => by simp [cssCheckX_withPauli, if_neg h₂]⟩
  · exact ⟨0, fun u v => by simp [cssCheckZ_withPauli, if_neg h₁]⟩

/-- Coherent linearity keeps the same survivor for a superposition of one-copy Pauli faults.
The residual amplitudes are summed before taking probabilities. -/
theorem cssOneBad_coherent_accepted_survivor {n : ℕ} {α : Type*} [Fintype α]
    (V : AddSubgroup (Fin n → ZMod 2)) (s : ℂ) (i : Fin 4)
    (x z : α → Fin n → ZMod 2) (qx qz : Fin 4 → Fin n → ZMod 2) (coeff : α → ℂ) :
    let r := replacementLabels i qx qz
    ∃ measured : (Fin 3 → Fin n → ZMod 2) → ℂ, ∀ u v,
      (∑ k, coeff k * cssOneBadComponent V s i (x k) (z k) qx qz u v) =
        cssWithPauli V s r.1 r.2 u * measured v := by
  dsimp only
  choose measured h using fun k : α => cssOneBad_accepted_survivor V s i (x k) (z k) qx qz
  refine ⟨fun v => ∑ k, coeff k * measured k v, ?_⟩
  intro u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [h k u v]
  ring

end QSampVerif.Distillation
