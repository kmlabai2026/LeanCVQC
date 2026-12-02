import Theorems.Lem_QSampVerif_DistillationOperatorReplay

set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Key (m : ℕ) := Word m × Word m
private abbrev Copies (n : ℕ) := Fin 4 → Word n
private abbrev Reports (n : ℕ) := Fin 3 → Word n

/-- The fresh consumed pad expressed in the actual measurement basis. -/
def measuredBasisPad {m : ℕ} {A : Type*} (p : Key m) (ψ : Word m × A → ℂ) :
    Word m × A → ℂ :=
  fun x => PauliBinary.sign (p.2 ⬝ᵥ (x.1 + p.1)) * ψ (x.1 + p.1, x.2)

private theorem word_double_add {m : ℕ} (x : Word m) : x + x = 0 := by
  funext j
  exact (by decide : ∀ a : ZMod 2, a + a = 0) (x j)

private theorem rawReport_eq_paddedBranch {m : ℕ} {A R B : Type*} [Fintype A]
    (M : Matrix (Word m × (R × B)) (Word m × A) ℂ) (p : Key m) (y : Word m)
    (report : R) (ψ : Word m × A → ℂ) :
    (fun b => (M *ᵥ measuredBasisPad p ψ) (y + p.1, (report, b))) =
      (retainedPaddedBranch M y p).submatrix (fun b => (report, b)) id *ᵥ ψ := by
  funext b
  let e := (Equiv.addRight p.1).prodCongr (Equiv.refl A)
  let f := fun x => M (y + p.1, (report, b)) x * measuredBasisPad p ψ x
  change (∑ x, f x) = _
  rw [← Equiv.sum_comp e f]
  apply Finset.sum_congr rfl
  intro x _
  change M (y + p.1, (report, b)) (x.1 + p.1, x.2) *
      (PauliBinary.sign (p.2 ⬝ᵥ (x.1 + p.1 + p.1)) * ψ (x.1 + p.1 + p.1, x.2)) =
      M (y + p.1, (report, b)) (x.1 + p.1, x.2) * PauliBinary.sign (p.2 ⬝ᵥ x.1) * ψ x
  simp only [add_assoc, word_double_add, add_zero]
  rw [mul_assoc]

/-- The honest transport, prior carried operator, complete current attack, and
original raw report give the actual unaveraged physical branch. -/
noncomputable def physicalNodeRead {m : ℕ} {C A R B : Type*} [Fintype C] [Fintype A]
    (W : Matrix (Word m × A) C ℂ) (G : Matrix C C ℂ)
    (M : Matrix (Word m × (R × B)) (Word m × A) ℂ) (y : Word m) (p : Key m)
    (report : R) (seed : C → ℂ) : B → ℂ :=
  fun b => (M *ᵥ (W *ᵥ (G *ᵥ seed))) (y + p.1, (report, b))

/-- Exposing the actual unaveraged branch requires exactly one pad-transport
identity on the chosen honest live-wire splitting. -/
theorem physicalNodeRead_factor {m : ℕ} {C A R B : Type*} [Fintype C] [Fintype A] [DecidableEq C]
    (W : Matrix (Word m × A) C ℂ) (hW : Wᴴ * W = 1) (G : Matrix C C ℂ)
    (M : Matrix (Word m × (R × B)) (Word m × A) ℂ) (y : Word m) (p : Key m)
    (report : R) (seed : C → ℂ) (prepared : Word m × A → ℂ)
    (hPrep : W *ᵥ seed = measuredBasisPad p prepared) :
    physicalNodeRead W G M y p report seed =
      (retainedPaddedBranch (M * (W * G * Wᴴ)) y p).submatrix (fun b => (report, b)) id *ᵥ prepared := by
  unfold physicalNodeRead
  rw [← carriedOperator_transport W hW G M seed, hPrep]
  exact rawReport_eq_paddedBranch _ p y report prepared

private theorem amplitudeDensity_mulVec {A B : Type*} [Fintype A] (K : Matrix B A ℂ) (x : A → ℂ) :
    amplitudeDensity (K *ᵥ x) = K * amplitudeDensity x * Kᴴ := by
  unfold amplitudeDensity
  rw [Matrix.vecMulVec_eq Unit, Matrix.vecMulVec_eq Unit, ← Matrix.conjTranspose_replicateCol,
    ← Matrix.conjTranspose_replicateCol, Matrix.replicateCol_mulVec, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem select_density_at_report {A R B : Type*} [Fintype A]
    (K : Matrix (R × B) A ℂ) (ψ : A → ℂ) (r : R) :
    (K * amplitudeDensity ψ * Kᴴ).submatrix (fun b => (r, b)) (fun b => (r, b)) =
      amplitudeDensity (K.submatrix (fun b => (r, b)) id *ᵥ ψ) := by
  rw [← amplitudeDensity_mulVec]
  rfl

/-- Average the actual retained raw report in one joint round. The incoming
carried operator is included before the Pauli coefficient is taken. -/
theorem physicalNodeRead_partial_twirl {m : ℕ} {C A R B : Type*} [Fintype C] [Fintype A] [DecidableEq C]
    (W : Matrix (Word m × A) C ℂ) (hW : Wᴴ * W = 1) (G : Matrix C C ℂ)
    (M : Matrix (Word m × (R × B)) (Word m × A) ℂ) (y : Word m) (report : R)
    (seed : Key m → C → ℂ) (prepared : Word m × A → ℂ)
    (hPrep : ∀ p, W *ᵥ seed p = measuredBasisPad p prepared) :
    let J := M * (W * G * Wᴴ)
    (Fintype.card (Key m) : ℂ)⁻¹ •
      (∑ p : Key m, amplitudeDensity (physicalNodeRead W G M y p report (seed p))) =
      ∑ q : Key m, amplitudeDensity
        ((retainedDecodedPauliBranch (measuredPauliCoeff J) y q).submatrix
          (fun b => (report, b)) id *ᵥ prepared) := by
  dsimp only
  simp_rw [physicalNodeRead_factor W hW G M y _ report _ prepared (hPrep _)]
  have h := retainedReport_partial_twirl_actual (M * (W * G * Wᴴ)) (amplitudeDensity prepared) y
  let proj : Matrix (R × B) (R × B) ℂ →ₗ[ℂ] Matrix B B ℂ :=
    { toFun := fun D => D.submatrix (fun b => (report, b)) (fun b => (report, b))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hs := congrArg proj h
  simp only [map_smul, map_sum] at hs
  have hp (D : Matrix (R × B) (R × B) ℂ) :
      proj D = D.submatrix (fun b => (report, b)) (fun b => (report, b)) := rfl
  simpa only [hp, select_density_at_report] using hs

/-- The prepared ideal-data part of the actual four-child projection, with its
retained pad and spectator amplitudes. The consumed pad is supplied separately. -/
noncomputable def preparedPaddedCSSNode {n : ℕ} {S : Type*} (children : Fin 4 → Word n → ℂ)
    (aux : S → ℂ) (p : Key n) : Word (3 * n) × (Word n × S) → ℂ :=
  let ψ := (fun x : Copies n => ∏ j : Fin 4, children j (x j)) ∘ transversalBackward
  fun x => rootPad p (fun a : Word n × S => rawCSSBasis ψ a.1 (trapBlock x.1) * aux a.2) x.2

open Classical in
/-- An accepted chronological round equals the expansion by the recursively
carried, key-independent operator and the concrete CSS plaintext update.
The independent measured pad can be averaged while retaining the live pad and
all earlier ciphertext reports encoded in the incoming operator and attack. -/
theorem physicalCSSNodeRead_framed_twirl {n : ℕ} {C R S B : Type*}
    [Fintype C] [Fintype S] [DecidableEq C]
    (W : Matrix (Word (3 * n) × (Word n × S)) C ℂ) (hW : Wᴴ * W = 1) (G : Matrix C C ℂ)
    (M : Matrix (Word (3 * n) × (R × B)) (Word (3 * n) × (Word n × S)) ℂ)
    (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0) (bad : Fin 4 → Bool)
    (children : Fin 4 → Word n → ℂ)
    (hClean : ∀ j, bad j = false → ∃ c : ℂ, children j = fun x => cssAmplitudes V s x * c)
    (aux : S → ℂ) (p : Key n) (report : R) (r : Reports n)
    (seed : Key (3 * n) → C → ℂ)
    (hPrep : ∀ pad, W *ᵥ seed pad = measuredBasisPad pad (preparedPaddedCSSNode children aux p))
    (hAccept : r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V) :
    let J := M * (W * G * Wᴴ)
    (Fintype.card (Key (3 * n)) : ℂ)⁻¹ •
      (∑ pad : Key (3 * n), amplitudeDensity (physicalNodeRead W G M (trapJoin r) pad report (seed pad))) =
      ∑ q : Key (3 * n), amplitudeDensity
        (framedNodeResidual bad J q report *ᵥ rootPad p (fun x : Word n × S =>
          framedNode V s (measuredPaulisOfReport q) bad children r x.1 * aux x.2)) := by
  dsimp only
  rw [physicalNodeRead_partial_twirl W hW G M (trapJoin r) report seed _ hPrep]
  apply Finset.sum_congr rfl
  intro q _
  have he := acceptedPaddedCSSNode_framed V s hs bad children hClean aux p
    (M * (W * G * Wᴴ)) q report r
  unfold acceptedPaddedCSSNodeBranch at he
  dsimp only at he
  rw [if_pos hAccept] at he
  exact he

end QSampVerif.Distillation
