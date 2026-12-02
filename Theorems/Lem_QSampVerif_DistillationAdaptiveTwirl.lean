import Theorems.Lem_QSampVerif_DistillationRetainedReport

set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Masks (m : ℕ) := Word m × Word m
private abbrev Density (A : Type*) := Matrix A A ℂ

private noncomputable def conjugateMap {A B : Type*} [Fintype A] (M : Matrix B A ℂ) :
    Density A →ₗ[ℂ] Density B where
  toFun τ := M * τ * Mᴴ
  map_add' τ σ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c τ := by simp [Matrix.mul_smul, Matrix.smul_mul]

private def selectReport {R A : Type*} (r : R) : Density (R × A) →ₗ[ℂ] Density A where
  toFun τ := τ.submatrix (fun a => (r, a)) (fun a => (r, a))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- One fresh-pad round, with the prover's original output report selected only after
the complete round map acts. The accepted decoded outcomes can depend on that report. -/
noncomputable def acceptingPhysicalRound {m : ℕ} {C A R B : Type*} [Fintype C] [Fintype A]
    (pre : Matrix (Word m × A) C ℂ)
    (M : Matrix (Word m × (R × B)) (Word m × A) ℂ)
    (accepted : R → Finset (Word m)) (r : R) : Density C →ₗ[ℂ] Density B :=
  (selectReport r).comp ((Fintype.card (Masks m) : ℂ)⁻¹ •
    ∑ p : Masks m, ∑ y ∈ accepted r, conjugateMap (retainedPaddedBranch M y p * pre))

/-- The actual accepted round with its original fixed pad. -/
noncomputable def acceptingPhysicalRoundAt {m : ℕ} {C A R B : Type*} [Fintype C] [Fintype A]
    (pre : Matrix (Word m × A) C ℂ)
    (M : Matrix (Word m × (R × B)) (Word m × A) ℂ)
    (accepted : R → Finset (Word m)) (r : R) (p : Masks m) : Density C →ₗ[ℂ] Density B :=
  (selectReport r).comp (∑ y ∈ accepted r, conjugateMap (retainedPaddedBranch M y p * pre))

theorem acceptingPhysicalRound_average {m : ℕ} {C A R B : Type*} [Fintype C] [Fintype A]
    (pre : Matrix (Word m × A) C ℂ)
    (M : Matrix (Word m × (R × B)) (Word m × A) ℂ)
    (accepted : R → Finset (Word m)) (r : R) :
    acceptingPhysicalRound pre M accepted r =
      (Fintype.card (Masks m) : ℂ)⁻¹ • ∑ p, acceptingPhysicalRoundAt pre M accepted r p := by
  apply LinearMap.ext
  intro τ
  simp only [acceptingPhysicalRound, acceptingPhysicalRoundAt, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]

/-- The same accepted round, expanded in its fixed measured-copy Pauli labels. -/
noncomputable def acceptingTwirlRound {m : ℕ} {C A R B : Type*} [Fintype C] [Fintype A]
    (pre : Matrix (Word m × A) C ℂ)
    (M : Matrix (Word m × (R × B)) (Word m × A) ℂ)
    (accepted : R → Finset (Word m)) (r : R) : Density C →ₗ[ℂ] Density B :=
  (selectReport r).comp
    (∑ q : Masks m, ∑ y ∈ accepted r,
      conjugateMap (retainedDecodedPauliBranch (measuredPauliCoeff M) y q * pre))

/-- The single-round partial twirl commutes with selecting the actual retained report.
This is a matrix equality on arbitrary incoming states, including spectators. -/
theorem acceptingPhysicalRound_eq_twirl {m : ℕ} {C A R B : Type*} [Fintype C] [Fintype A]
    (pre : Matrix (Word m × A) C ℂ)
    (M : Matrix (Word m × (R × B)) (Word m × A) ℂ)
    (accepted : R → Finset (Word m)) (r : R) :
    acceptingPhysicalRound pre M accepted r = acceptingTwirlRound pre M accepted r := by
  apply LinearMap.ext
  intro τ
  simp only [acceptingPhysicalRound, acceptingTwirlRound, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, conjugateMap, LinearMap.coe_mk, AddHom.coe_mk]
  apply congrArg (selectReport r)
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simpa only [Matrix.mul_assoc] using retainedReport_postselected_twirl M (pre * τ * preᴴ) (accepted r)

/-- A finite protocol with a fresh consumed-pad register at every round. Later
operations may depend arbitrarily on the retained classical reports. The terminal
matrix can retain the complete report history in the output space. -/
inductive AdaptiveTwirlPlan (m : ℕ) (A R B : Type*) : ℕ → Type _
  | done (output : Matrix B A ℂ) : AdaptiveTwirlPlan m A R B 0
  | round {h : ℕ}
      (pre : Matrix (Word m × A) A ℂ)
      (attack : Matrix (Word m × (R × A)) (Word m × A) ℂ)
      (accepts : R → Finset (Word m))
      (next : R → AdaptiveTwirlPlan m A R B h) : AdaptiveTwirlPlan m A R B (h + 1)

/-- Run the actual adaptive protocol with its fresh physical pad averaged in each round. -/
noncomputable def AdaptiveTwirlPlan.physical {m : ℕ} {A R B : Type*} [Fintype A] [Fintype R] :
    {h : ℕ} → AdaptiveTwirlPlan m A R B h → Density A →ₗ[ℂ] Density B
  | _, .done out => conjugateMap out
  | _, .round pre attack accepts next =>
    ∑ r, (next r).physical.comp (acceptingPhysicalRound pre attack accepts r)

/-- Expand the adaptive protocol into fixed measured-Pauli histories. All continuations
still act on the original retained reports and never receive the Pauli labels. -/
noncomputable def AdaptiveTwirlPlan.twirled {m : ℕ} {A R B : Type*} [Fintype A] [Fintype R] :
    {h : ℕ} → AdaptiveTwirlPlan m A R B h → Density A →ₗ[ℂ] Density B
  | _, .done out => conjugateMap out
  | _, .round pre attack accepts next =>
    ∑ r, (next r).twirled.comp (acceptingTwirlRound pre attack accepts r)

/-- The adaptive, report-retaining channel equals its expansion into the twirled
Pauli histories, with no product assumption on the prover's operation or memory. -/
theorem AdaptiveTwirlPlan.physical_eq_twirled {A R B : Type*} [Fintype A] [Fintype R] {h m : ℕ}
    (P : AdaptiveTwirlPlan m A R B h) : P.physical = P.twirled := by
  induction P with
  | done _ => rfl
  | round pre attack accepts next ih =>
    simp only [AdaptiveTwirlPlan.physical, AdaptiveTwirlPlan.twirled, ih, acceptingPhysicalRound_eq_twirl]

/-- One step of the expanded history sum, including every retained report and its
decoded and Pauli refinements. -/
theorem AdaptiveTwirlPlan.twirled_round_apply {A R B : Type*} [Fintype A] [Fintype R] {h m : ℕ}
    (pre : Matrix (Word m × A) A ℂ)
    (attack : Matrix (Word m × (R × A)) (Word m × A) ℂ)
    (accepts : R → Finset (Word m)) (next : R → AdaptiveTwirlPlan m A R B h) (τ : Density A) :
    (AdaptiveTwirlPlan.round pre attack accepts next).twirled τ =
      ∑ r, ∑ q : Masks m, ∑ y ∈ accepts r,
        (next r).twirled (selectReport r
          (let K := retainedDecodedPauliBranch (measuredPauliCoeff attack) y q * pre
           K * τ * Kᴴ)) := by
  simp only [AdaptiveTwirlPlan.twirled, LinearMap.sum_apply, LinearMap.comp_apply,
    acceptingTwirlRound, conjugateMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum]

/-- The unaveraged adaptive run with the original consumed pad assigned at each
public round. The assignment is reused across all retained-report continuations. -/
noncomputable def AdaptiveTwirlPlan.physicalAt {m : ℕ} {A R B : Type*} [Fintype A] [Fintype R] :
    {h : ℕ} → AdaptiveTwirlPlan m A R B h → (Fin h → Masks m) → Density A →ₗ[ℂ] Density B
  | _, .done out, _ => conjugateMap out
  | _, .round pre attack accepts next, keys => ∑ r,
    ((next r).physicalAt (Fin.tail keys)).comp (acceptingPhysicalRoundAt pre attack accepts r (keys 0))

private def splitPadSequence (m h : ℕ) : (Fin (h + 1) → Masks m) ≃ Masks m × (Fin h → Masks m) where
  toFun p := (p 0, Fin.tail p)
  invFun p := Fin.cons p.1 p.2
  left_inv := Fin.cons_self_tail
  right_inv p := by
    apply Prod.ext
    · rfl
    · funext j
      rfl

private theorem map_average_comp {P Q A B : Type*} [Fintype P] [Fintype Q]
    (δ ε : ℂ) (L : Q → Density A →ₗ[ℂ] Density B) (C : P → Density A →ₗ[ℂ] Density A) :
    (ε * δ) • (∑ p, ∑ q, (L q).comp (C p)) =
      (ε • ∑ q, L q).comp (δ • ∑ p, C p) := by
  apply LinearMap.ext
  intro τ
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_sum, map_smul,
    ← Finset.smul_sum, smul_smul]
  rw [show (∑ p : P, ∑ q : Q, L q (C p τ)) = ∑ q : Q, ∑ p : P, L q (C p τ) from Finset.sum_comm]
  rw [mul_comm ε δ]

/-- A single average over the original prescribed consumed-pad sequence gives
exactly the staged adaptive channel. This holds with the report memory intact. -/
theorem AdaptiveTwirlPlan.physicalAt_average {m : ℕ} {A R B : Type*} [Fintype A] [Fintype R] {h : ℕ}
    (P : AdaptiveTwirlPlan m A R B h) :
    ((Fintype.card (Masks m) : ℂ) ^ h)⁻¹ • (∑ keys : Fin h → Masks m, P.physicalAt keys) = P.physical := by
  induction P with
  | done out =>
    simp [AdaptiveTwirlPlan.physicalAt, AdaptiveTwirlPlan.physical]
  | @round h pre attack accepts next ih =>
    let d : ℂ := Fintype.card (Masks m)
    let L (r : R) := fun p => (next r).physicalAt p
    let C (r : R) := fun p => acceptingPhysicalRoundAt pre attack accepts r p
    change (d ^ (h + 1))⁻¹ • (∑ keys : Fin (h + 1) → Masks m,
      ∑ r, (L r (Fin.tail keys)).comp (C r (keys 0))) =
      ∑ r, (next r).physical.comp (acceptingPhysicalRound pre attack accepts r)
    rw [Finset.sum_comm, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro r _
    let e := splitPadSequence m h
    change (d ^ (h + 1))⁻¹ • (∑ keys : Fin (h + 1) → Masks m,
      (L r (e keys).2).comp (C r (e keys).1)) = _
    rw [Equiv.sum_comp e (fun p => (L r p.2).comp (C r p.1)), Fintype.sum_prod_type]
    rw [pow_succ', mul_inv_rev, map_average_comp]
    change ((d ^ h)⁻¹ • ∑ q, (next r).physicalAt q).comp
      (d⁻¹ • ∑ p, acceptingPhysicalRoundAt pre attack accepts r p) = _
    rw [ih r, ← acceptingPhysicalRound_average]

/-- Exact twirl of the simultaneous uniform average over the original full
consumed-pad sequence for an adaptive attack. -/
theorem AdaptiveTwirlPlan.explicit_average_eq_twirled {m : ℕ} {A R B : Type*}
    [Fintype A] [Fintype R] {h : ℕ} (P : AdaptiveTwirlPlan m A R B h) :
    ((Fintype.card (Masks m) : ℂ) ^ h)⁻¹ • (∑ keys : Fin h → Masks m, P.physicalAt keys) = P.twirled :=
  P.physicalAt_average.trans P.physical_eq_twirled

end QSampVerif.Distillation
