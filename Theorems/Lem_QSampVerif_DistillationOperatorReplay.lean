import Theorems.Lem_QSampVerif_DistillationOuterPaddedRoot

set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Reports (n : ℕ) := Fin 3 → Word n

noncomputable def amplitudeDensity {B : Type*} (x : B → ℂ) : Matrix B B ℂ :=
  Matrix.vecMulVec x (star x)

private theorem amplitudeDensity_sign {B : Type*} (c : ZMod 2) (x : B → ℂ) :
    amplitudeDensity (PauliBinary.sign c • x) = amplitudeDensity x := by
  obtain hc | hc := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c
  all_goals
    ext i j
    simp [amplitudeDensity, Matrix.vecMulVec_apply, hc]

private theorem rootPad_smul {n : ℕ} {S : Type*} (p : Key n) (c : ℂ) (x : Word n × S → ℂ) :
    rootPad p (c • x) = c • rootPad p x := by
  funext y
  simp [rootPad, mul_left_comm]

/-- Record the fixed joint residual. A good parent carries its Pauli byproduct
outside the plaintext frame. A bad parent keeps the original residual. -/
noncomputable def framedNodeResidual {n : ℕ} {R S B : Type*} [Fintype S] (bad : Fin 4 → Bool)
    (M : Matrix (Word (3 * n) × (R × B)) (Word (3 * n) × (Word n × S)) ℂ)
    (q : Key (3 * n)) (report : R) : Matrix B (Word n × S) ℂ :=
  let P := measuredPaulisOfReport q
  if parentBad bad then retainedPauliResidual M q report
  else residualWithRootPauli (retainedPauliResidual M q report)
    (replacementLabels (selectedBadChild bad) P.x P.z)

/-- The exact output density of the joint node is a product-body refinement
under the outgoing independent live pad, followed by its single fixed residual.
The assertion holds for every decoded report, including rejected reports. -/
theorem acceptedPaddedCSSNode_framed {n : ℕ} {R S B : Type*} [Fintype S]
    (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0) (bad : Fin 4 → Bool)
    (children : Fin 4 → Word n → ℂ)
    (hClean : ∀ j, bad j = false → ∃ c : ℂ, children j = fun x => cssAmplitudes V s x * c)
    (aux : S → ℂ) (p : Key n)
    (M : Matrix (Word (3 * n) × (R × B)) (Word (3 * n) × (Word n × S)) ℂ)
    (q : Key (3 * n)) (report : R) (r : Reports n) :
    amplitudeDensity (acceptedPaddedCSSNodeBranch V children aux p M q report r) =
      amplitudeDensity (framedNodeResidual bad M q report *ᵥ rootPad p (fun x : Word n × S =>
        framedNode V s (measuredPaulisOfReport q) bad children r x.1 * aux x.2)) := by
  rw [acceptedPaddedCSSNodeBranch_eq, measuredPauliFrameSign, amplitudeDensity_sign]
  let P := measuredPaulisOfReport q
  let Q := replacementLabels (selectedBadChild bad) P.x P.z
  let R₀ := retainedPauliResidual M q report
  cases hBad : parentBad bad
  · have hFact (u : Word n) := acceptedNode_clean_factor V s hs P bad children hBad hClean r u
    have hBody : (fun x : Word n × S => acceptedNode V P children r x.1 * aux x.2) =
        rootPad Q (fun x : Word n × S => framedNode V s P bad children r x.1 * aux x.2) := by
      funext x
      rw [hFact x.1]
      simp only [framedNode, hBad, Bool.false_eq_true, ↓reduceIte, rootPad, cssWithPauli, Q]
      ring
    change amplitudeDensity (R₀ *ᵥ rootPad p (fun x : Word n × S => acceptedNode V P children r x.1 * aux x.2)) =
      amplitudeDensity (framedNodeResidual bad M q report *ᵥ rootPad p _)
    have hRes : framedNodeResidual bad M q report = residualWithRootPauli R₀ Q := by
      simp only [framedNodeResidual, hBad, Bool.false_eq_true, ↓reduceIte, Q, P, R₀]
    rw [hBody, hRes, rootPad_commute Q p, Matrix.mulVec_smul, residualWithRootPauli_apply,
      padCharacter, amplitudeDensity_sign]
  · simp only [framedNodeResidual, framedNode, hBad, ↓reduceIte]

/-- Pull the previous history's joint operator through the prescribed honest
isometry and into the argument of the next complete round operation. -/
theorem carriedOperator_transport {A D B : Type*} [Fintype A] [Fintype D] [DecidableEq A]
    (W : Matrix D A ℂ) (hW : Wᴴ * W = 1) (G : Matrix A A ℂ) (M : Matrix B D ℂ) (ψ : A → ℂ) :
    (M * (W * G * Wᴴ)) *ᵥ (W *ᵥ ψ) = M *ᵥ (W *ᵥ (G *ᵥ ψ)) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  calc
    _ = M * W * G * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hW, Matrix.mul_one]

/-- Recursively compute the single carried ciphertext operator at every outer
history prefix. The attack can depend on all earlier retained raw reports.
The support, circuit and current Pauli label determine the correction. -/
noncomputable def replayOuterOperator {n : ℕ} {R : Type*} (S : ℕ → Type*)
    [∀ k, Fintype (S k)]
    (initial : Matrix (Word n × S 0) (Word n × S 0) ℂ)
    (transport : ∀ k, Matrix (Word (3 * n) × (Word n × S (k + 1))) (Word n × S k) ℂ)
    (attack : ∀ k, (Fin k → R) →
      Matrix (Word (3 * n) × (R × (Word n × S (k + 1)))) (Word (3 * n) × (Word n × S (k + 1))) ℂ)
    (bad : ℕ → Fin 4 → Bool) :
    (k : ℕ) → (Fin k → Key (3 * n) × R) → Matrix (Word n × S k) (Word n × S k) ℂ
  | 0, _ => initial
  | k + 1, path =>
    let p := Fin.init path
    let previous := replayOuterOperator S initial transport attack bad k p
    let q := path (Fin.last k)
    let W := transport k
    let M := attack k (fun j => (p j).2) * (W * previous * Wᴴ)
    framedNodeResidual (bad k) M q.1 q.2

/-- The operator from a full prefix implements its actual accepted joint
projection on the next four factors, with the surviving pad still in place.
This applies at every chronological node, for arbitrary earlier ciphertext
reports, Pauli labels, and untouched registers. -/
theorem replayOuterOperator_actual_step {n : ℕ} {R : Type*} (S : ℕ → Type*) [∀ k, Fintype (S k)]
    (initial : Matrix (Word n × S 0) (Word n × S 0) ℂ)
    (transport : ∀ k, Matrix (Word (3 * n) × (Word n × S (k + 1))) (Word n × S k) ℂ)
    (attack : ∀ k, (Fin k → R) →
      Matrix (Word (3 * n) × (R × (Word n × S (k + 1)))) (Word (3 * n) × (Word n × S (k + 1))) ℂ)
    (bad : ℕ → Fin 4 → Bool) (k : ℕ) (history : Fin k → Key (3 * n) × R)
    (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0)
    (children : Fin 4 → Word n → ℂ)
    (hClean : ∀ j, bad k j = false → ∃ c : ℂ, children j = fun x => cssAmplitudes V s x * c)
    (aux : S (k + 1) → ℂ) (p : Key n) (q : Key (3 * n)) (report : R) (r : Reports n) :
    let previous := replayOuterOperator S initial transport attack bad k history
    let W := transport k
    let M := attack k (fun j => (history j).2) * (W * previous * Wᴴ)
    let next := replayOuterOperator S initial transport attack bad (k + 1) (Fin.snoc history (q, report))
    amplitudeDensity (acceptedPaddedCSSNodeBranch V children aux p M q report r) =
      amplitudeDensity (next *ᵥ rootPad p (fun x : Word n × S (k + 1) =>
        framedNode V s (measuredPaulisOfReport q) (bad k) children r x.1 * aux x.2)) := by
  dsimp only
  simp only [replayOuterOperator, Fin.init_snoc, Fin.snoc_last]
  exact acceptedPaddedCSSNode_framed V s hs (bad k) children hClean aux p _ q report r

end QSampVerif.Distillation
