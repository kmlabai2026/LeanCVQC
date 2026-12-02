import Theorems.Lem_QSampVerif_DistillationOuterCSSNode

set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix MatrixOrder ComplexOrder

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Key (m : ℕ) := Word m × Word m
private abbrev Reports (n : ℕ) := Fin 3 → Word n
private abbrev Copies (n : ℕ) := Fin 4 → Word n

private theorem refMass_nonnegative {A B : Type*} [Fintype A] [Fintype B]
    (Ω : Matrix A A ℂ) (hΩ : Ω.PosSemidef) (K : Matrix B A ℂ) : 0 ≤ refMass Ω K :=
  (RCLike.nonneg_iff.mp (hΩ.mul_mul_conjTranspose_same K).trace_nonneg).1

private theorem dyad_mulVec {A B : Type*} [Fintype A] (L : Matrix B A ℂ) (x : A → ℂ) :
    Matrix.vecMulVec (L *ᵥ x) (star (L *ᵥ x)) = L * Matrix.vecMulVec x (star x) * Lᴴ := by
  rw [Matrix.vecMulVec_eq Unit, Matrix.vecMulVec_eq Unit, ← Matrix.conjTranspose_replicateCol,
    ← Matrix.conjTranspose_replicateCol, Matrix.replicateCol_mulVec, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem dyad_trace_re {A : Type*} [Fintype A] (ψ : A → ℂ) :
    (Matrix.vecMulVec ψ (star ψ)).trace.re = ∑ a, ‖ψ a‖ ^ 2 := by
  rw [Matrix.trace_vecMulVec]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Each fixed Pauli/report residual of a complete contractive round is itself
norm nonincreasing, including its action on arbitrary untouched quantum data. -/
theorem retainedPauliResidual_contract {m : ℕ} {A R B : Type*}
    [Fintype A] [Fintype R] [Fintype B] [DecidableEq A]
    (M : Matrix (Word m × (R × B)) (Word m × A) ℂ) (hM : IsKrausContraction M)
    (q : Key m) (r : R) (ψ : A → ℂ) :
    (∑ b, ‖(retainedPauliResidual M q r *ᵥ ψ) b‖ ^ 2) ≤ ∑ a, ‖ψ a‖ ^ 2 := by
  let Ω := Matrix.vecMulVec ψ (star ψ)
  have hΩ : Ω.PosSemidef := Matrix.posSemidef_vecMulVec_self_star ψ
  have hBudget := outerResidual_joint_reference_step (1 : Matrix (Word m × A) (Word m × A) ℂ)
    M hM Ω hΩ
  simp only [Matrix.mul_one, refMass, Matrix.one_mul, Matrix.conjTranspose_one,
    extendMeasuredReference_trace] at hBudget
  have hq : (∑ s : R, refMass Ω (retainedPauliResidual M q s)) ≤
      ∑ p : Key m, ∑ s : R, refMass Ω (retainedPauliResidual M p s) :=
    Finset.single_le_sum (fun p _ => Finset.sum_nonneg fun s _ =>
      refMass_nonnegative Ω hΩ (retainedPauliResidual M p s)) (Finset.mem_univ q)
  have hr : refMass Ω (retainedPauliResidual M q r) ≤
      ∑ s : R, refMass Ω (retainedPauliResidual M q s) :=
    Finset.single_le_sum (fun s _ => refMass_nonnegative Ω hΩ (retainedPauliResidual M q s))
      (Finset.mem_univ r)
  have h := hr.trans (hq.trans hBudget)
  unfold refMass at h
  rw [← dyad_mulVec, dyad_trace_re, dyad_trace_re] at h
  exact h

/-- At a fixed final retained report, apply the actual projected map of its joint
Pauli branch to the four previously replayed subtree states. -/
noncomputable def acceptedOuterRootBranch {n h : ℕ} {R S B : Type*} [Fintype S]
    (V : AddSubgroup (Word n)) (s : ℂ) (children : Fin 4 → CSSOuterTree n h)
    (K : LeafOperators n (h + 1)) (aux : S → ℂ)
    (M : Matrix (Word (3 * n) × (R × B)) (Word (3 * n) × (Word n × S)) ℂ)
    (q : Key (3 * n)) (report : R) (r : TreeReports n (h + 1)) : B → ℂ :=
  open Classical in
  let r₀ : Reports n := r.2
  let ψ := (fun x : Copies n => ∏ j : Fin 4,
    framedTree V s ((children j).instantiate (cssAmplitudes V s) (K j)) (r.1 j) (x j)) ∘ transversalBackward
  let input := fun x : Word (3 * n) × (Word n × S) => rawCSSBasis ψ x.2.1 (trapBlock x.1) * aux x.2.2
  let branch := (retainedDecodedPauliBranch (measuredPauliCoeff M) (trapJoin r₀) q).submatrix
    (fun b => (report, b)) id
  if r₀ 0 ∈ V ∧ r₀ 1 ∈ cssPhaseStabilizers V ∧ r₀ 2 ∈ V then branch *ᵥ input else 0

/-- The concrete retained root branch coherently matches the raw CSS tree output.
All earlier raw reports remain part of the branch index. -/
theorem acceptedOuterRootBranch_eq_replay {n h : ℕ} {R S B : Type*} [Fintype S]
    (V : AddSubgroup (Word n)) (s : ℂ) (children : Fin 4 → CSSOuterTree n h)
    (K : LeafOperators n (h + 1)) (aux : S → ℂ)
    (M : Matrix (Word (3 * n) × (R × B)) (Word (3 * n) × (Word n × S)) ℂ)
    (q : Key (3 * n)) (report : R) (r : TreeReports n (h + 1)) :
    let H := CSSOuterTree.node (measuredPaulisOfReport q) children
    let T := H.instantiate (cssAmplitudes V s) K
    acceptedOuterRootBranch V s children K aux M q report r =
      measuredPauliFrameSign q • (retainedPauliResidual M q report *ᵥ
        (fun x : Word n × S => rawTreeRoot V s T r x.1 * aux x.2)) := by
  classical
  dsimp only
  unfold acceptedOuterRootBranch
  dsimp only
  split
  · rename_i hAccept
    exact retainedCSSNode_fromJointPauli V _ aux M q report r.2 hAccept
  · rename_i hAccept
    simp [rawTreeRoot, CSSOuterTree.instantiate, acceptedNode, acceptedPhysicalCSS, hAccept]
    change 0 = measuredPauliFrameSign q • (retainedPauliResidual M q report *ᵥ (0 : Word n × S → ℂ))
    simp

private theorem frameSign_dyad {n : ℕ} {B : Type*} (q : Key (3 * n)) (ψ : B → ℂ) :
    Matrix.vecMulVec (measuredPauliFrameSign q • ψ) (star (measuredPauliFrameSign q • ψ)) =
      Matrix.vecMulVec ψ (star ψ) := by
  let t := trapBlock q.2 1 ⬝ᵥ trapBlock q.1 1
  obtain ht | ht := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) t
  all_goals
    ext i j
    simp [Matrix.vecMulVec_apply, measuredPauliFrameSign, show trapBlock q.2 1 ⬝ᵥ trapBlock q.1 1 = t from rfl, ht]

private theorem rootPad_zero {n : ℕ} {S : Type*} (ψ : Word n × S → ℂ) :
    rootPad (0, 0) ψ = ψ := by
  funext x
  simp [rootPad]

open Classical in
/-- At the concrete final twirled report, summing every inner Kraus and measurement
refinement below the exact whole-leaf threshold yields a single ciphertext residual
acting on the ideal root and auxiliary state. -/
theorem acceptedOuterRootBranch_density {n h : ℕ} {R S B J : Type*}
    [Fintype R] [Fintype S] [Fintype B] [Fintype J]
    (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0)
    (hNorm : vectorWeight (cssAmplitudes V s) = 1)
    (children : Fin 4 → CSSOuterTree n h) (K : J → LeafOperators n (h + 1))
    (aux : S → ℂ)
    (M : Matrix (Word (3 * n) × (R × B)) (Word (3 * n) × (Word n × S)) ℂ)
    (hM : IsKrausContraction M) (q : Key (3 * n)) (report : R)
    (hLeaves : (CSSOuterTree.node (measuredPaulisOfReport q) children).supportTree.badLeafCount < 2 ^ (h + 1))
    (hKraus : let H := CSSOuterTree.node (measuredPaulisOfReport q) children
      (∑ a, (H.jointOperator (K a))ᴴ * H.jointOperator (K a)) ≤ 1) :
    let H := CSSOuterTree.node (measuredPaulisOfReport q) children
    let T := fun a => H.instantiate (cssAmplitudes V s) (K a)
    let mass := ∑ a, treeMass V s (T a)
    let residual := residualWithRootPauli (retainedPauliResidual M q report) H.rootReplacement
    let target := residual *ᵥ (fun x : Word n × S => cssAmplitudes V s x.1 * aux x.2)
    let out := fun a r => acceptedOuterRootBranch V s children (K a) aux M q report r
    (∑ a, ∑ r : TreeReports n (h + 1), Matrix.vecMulVec (out a r) (star (out a r))) =
      (mass : ℂ) • Matrix.vecMulVec target (star target) ∧ 0 ≤ mass ∧ mass ≤ 1 := by
  dsimp only
  let H := CSSOuterTree.node (measuredPaulisOfReport q) children
  obtain ⟨_, h0, h1, hd⟩ := H.correlated_ciphertext_density_below_threshold V s hs hNorm hLeaves K
    hKraus (retainedPauliResidual M q report) (retainedPauliResidual_contract M hM q report) aux
  have hD := hd (0, 0)
  dsimp only at hD
  simp only [rootPad_zero] at hD
  refine ⟨?_, h0, h1⟩
  simp only [acceptedOuterRootBranch_eq_replay, frameSign_dyad]
  exact hD

end QSampVerif.Distillation
