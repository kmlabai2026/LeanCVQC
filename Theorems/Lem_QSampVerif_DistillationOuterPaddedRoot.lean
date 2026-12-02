import Theorems.Lem_QSampVerif_DistillationOuterRoot

set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix MatrixOrder ComplexOrder

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Key (m : ℕ) := Word m × Word m
private abbrev Copies (n : ℕ) := Fin 4 → Word n
private abbrev Reports (n : ℕ) := Fin 3 → Word n

private theorem measuredWordSlice_eval {m : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (y : Word m) (ψ : Word m × A → ℂ) :
    measuredWordSlice y *ᵥ ψ = fun a => ψ (y, a) := by
  funext a
  change (∑ x : Word m × A, (if x.1 = y ∧ x.2 = a then (1 : ℂ) else 0) * ψ x) = _
  rw [Finset.sum_eq_single (y, a)]
  · simp
  · intro x _ hx
    have he : ¬ (x.1 = y ∧ x.2 = a) := fun h => hx (Prod.ext h.1 h.2)
    simp [he]
  · simp

private theorem sign_frame_square {n : ℕ} (q : Key (3 * n)) :
    measuredPauliFrameSign q * measuredPauliFrameSign q = 1 := by
  unfold measuredPauliFrameSign
  rw [← PauliBinary.sign_add, (by decide : ∀ c : ZMod 2, c + c = 0), PauliBinary.sign_zero]

/-- Project the actual twirled joint node, keeping the survivor pad independent
of the consumed measured-basis pad. -/
noncomputable def acceptedPaddedCSSNodeBranch {n : ℕ} {R S B : Type*} [Fintype S]
    (V : AddSubgroup (Word n)) (children : Fin 4 → Word n → ℂ) (aux : S → ℂ) (p : Key n)
    (M : Matrix (Word (3 * n) × (R × B)) (Word (3 * n) × (Word n × S)) ℂ)
    (q : Key (3 * n)) (report : R) (r : Reports n) : B → ℂ :=
  open Classical in
  let ψ := (fun x : Copies n => ∏ j : Fin 4, children j (x j)) ∘ transversalBackward
  let input := fun x : Word (3 * n) × (Word n × S) =>
    rootPad p (fun a : Word n × S => rawCSSBasis ψ a.1 (trapBlock x.1) * aux a.2) x.2
  let branch := (retainedDecodedPauliBranch (measuredPauliCoeff M) (trapJoin r) q).submatrix
    (fun b => (report, b)) id
  if r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V then branch *ᵥ input else 0

/-- The exact physical twirled report agrees with the accepted node and retained
live pad, with a fixed outer sign. -/
theorem acceptedPaddedCSSNodeBranch_eq {n : ℕ} {R S B : Type*} [Fintype S]
    (V : AddSubgroup (Word n)) (children : Fin 4 → Word n → ℂ) (aux : S → ℂ) (p : Key n)
    (M : Matrix (Word (3 * n) × (R × B)) (Word (3 * n) × (Word n × S)) ℂ)
    (q : Key (3 * n)) (report : R) (r : Reports n) :
    acceptedPaddedCSSNodeBranch V children aux p M q report r =
      measuredPauliFrameSign q • (retainedPauliResidual M q report *ᵥ rootPad p
        (fun x : Word n × S => acceptedNode V (measuredPaulisOfReport q) children r x.1 * aux x.2)) := by
  classical
  unfold acceptedPaddedCSSNodeBranch
  dsimp only
  split
  · rename_i hAccept
    let ψ := (fun x : Copies n => ∏ j : Fin 4, children j (x j)) ∘ transversalBackward
    let input := fun x : Word (3 * n) × (Word n × S) =>
      rootPad p (fun a : Word n × S => rawCSSBasis ψ a.1 (trapBlock x.1) * aux a.2) x.2
    let y := trapJoin r + q.1
    let σ := measuredPauliFrameSign q
    let η := PauliBinary.sign (q.2 ⬝ᵥ y)
    let A := retainedPauliResidual M q report
    let C := measuredWordSlice (A := Word n × S) y
    let target := rootPad p (fun x : Word n × S =>
      acceptedNode V (measuredPaulisOfReport q) children r x.1 * aux x.2)
    have hNode (u : Word n) :
        acceptedNode V (measuredPaulisOfReport q) children r u =
          σ * (η * rawCSSBasis ψ u (trapBlock y)) := by
      unfold acceptedNode acceptedPhysicalCSS
      rw [if_pos hAccept]
      exact rawCSSBasis_measuredPauli q ψ u r
    have hInput : η • (C *ᵥ input) = σ • target := by
      rw [show C *ᵥ input = (fun a => input (y, a)) from measuredWordSlice_eval y input]
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, input, target, rootPad, hNode,
        ← mul_assoc]
      have he : σ * σ = 1 := sign_frame_square q
      rw [mul_comm σ (PauliBinary.sign (p.2 ⬝ᵥ (x.1 + p.1))),
        mul_assoc (PauliBinary.sign (p.2 ⬝ᵥ (x.1 + p.1))) σ σ, he, mul_one]
      ring
    rw [retainedDecodedPauliBranch_factor]
    change (η • (A * C : Matrix B (Word (3 * n) × (Word n × S)) ℂ)) *ᵥ input =
      σ • (A *ᵥ target)
    calc
      _ = η • (A *ᵥ (C *ᵥ input)) := by
        rw [Matrix.smul_mulVec]
        congr 1
        exact (Matrix.mulVec_mulVec _ _ _).symm
      _ = A *ᵥ (η • (C *ᵥ input)) := (Matrix.mulVec_smul _ _ _).symm
      _ = _ := by rw [hInput, Matrix.mulVec_smul]
  · rename_i hAccept
    have hp : rootPad p (0 : Word n × S → ℂ) = 0 := by funext x; simp [rootPad]
    simp [acceptedNode, acceptedPhysicalCSS, hAccept]
    rw [show (fun _ : Word n × S => (0 : ℂ)) = 0 from rfl, hp, Matrix.mulVec_zero, smul_zero]

/-- The final joint report acts on the tree's already-replayed children. -/
noncomputable def acceptedPaddedOuterRootBranch {n h : ℕ} {R S B : Type*} [Fintype S]
    (V : AddSubgroup (Word n)) (s : ℂ) (children : Fin 4 → CSSOuterTree n h)
    (K : LeafOperators n (h + 1)) (aux : S → ℂ) (p : Key n)
    (M : Matrix (Word (3 * n) × (R × B)) (Word (3 * n) × (Word n × S)) ℂ)
    (q : Key (3 * n)) (report : R) (r : TreeReports n (h + 1)) : B → ℂ :=
  acceptedPaddedCSSNodeBranch V
    (fun j => framedTree V s ((children j).instantiate (cssAmplitudes V s) (K j)) (r.1 j))
    aux p M q report r.2

/-- Keep the root pad through the final actual projection of every plaintext
measurement refinement. -/
theorem acceptedPaddedOuterRootBranch_eq_replay {n h : ℕ} {R S B : Type*} [Fintype S]
    (V : AddSubgroup (Word n)) (s : ℂ) (children : Fin 4 → CSSOuterTree n h)
    (K : LeafOperators n (h + 1)) (aux : S → ℂ) (p : Key n)
    (M : Matrix (Word (3 * n) × (R × B)) (Word (3 * n) × (Word n × S)) ℂ)
    (q : Key (3 * n)) (report : R) (r : TreeReports n (h + 1)) :
    let H := CSSOuterTree.node (measuredPaulisOfReport q) children
    let T := H.instantiate (cssAmplitudes V s) K
    acceptedPaddedOuterRootBranch V s children K aux p M q report r =
      measuredPauliFrameSign q • (retainedPauliResidual M q report *ᵥ rootPad p
        (fun x : Word n × S => rawTreeRoot V s T r x.1 * aux x.2)) :=
  acceptedPaddedCSSNodeBranch_eq V
    (fun j => framedTree V s ((children j).instantiate (cssAmplitudes V s) (K j)) (r.1 j))
    aux p M q report r.2

private theorem signFrame_dyad {n : ℕ} {B : Type*} (q : Key (3 * n)) (ψ : B → ℂ) :
    Matrix.vecMulVec (measuredPauliFrameSign q • ψ) (star (measuredPauliFrameSign q • ψ)) =
      Matrix.vecMulVec ψ (star ψ) := by
  let t := trapBlock q.2 1 ⬝ᵥ trapBlock q.1 1
  obtain ht | ht := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) t
  all_goals
    ext i j
    simp [Matrix.vecMulVec_apply, measuredPauliFrameSign, show trapBlock q.2 1 ⬝ᵥ trapBlock q.1 1 = t from rfl, ht]

open Classical in
/-- Below threshold the complete accepted output of the actual final retained
Pauli/report branch is a scalar times one key-independent ciphertext residual.
The equation holds for each retained root pad, allowing its classical register
to remain in the final state. -/
theorem acceptedPaddedOuterRootBranch_density {n h : ℕ} {R S B J : Type*}
    [Fintype R] [Fintype S] [Fintype B] [Fintype J]
    (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0)
    (hNorm : vectorWeight (cssAmplitudes V s) = 1)
    (children : Fin 4 → CSSOuterTree n h) (K : J → LeafOperators n (h + 1))
    (aux : S → ℂ)
    (M : Matrix (Word (3 * n) × (R × B)) (Word (3 * n) × (Word n × S)) ℂ)
    (hM : IsKrausContraction M) (q : Key (3 * n)) (report : R)
    (hLeaves : (CSSOuterTree.node (measuredPaulisOfReport q) children).supportTree.badLeafCount < 2 ^ (h + 1))
    (hKraus : let H := CSSOuterTree.node (measuredPaulisOfReport q) children
      (∑ a, (H.jointOperator (K a))ᴴ * H.jointOperator (K a)) ≤ 1) (p : Key n) :
    let H := CSSOuterTree.node (measuredPaulisOfReport q) children
    let T := fun a => H.instantiate (cssAmplitudes V s) (K a)
    let mass := ∑ a, treeMass V s (T a)
    let residual := residualWithRootPauli (retainedPauliResidual M q report) H.rootReplacement
    let target := residual *ᵥ rootPad p (fun x : Word n × S => cssAmplitudes V s x.1 * aux x.2)
    let out := fun a r => acceptedPaddedOuterRootBranch V s children (K a) aux p M q report r
    (∑ a, ∑ r : TreeReports n (h + 1), Matrix.vecMulVec (out a r) (star (out a r))) =
      (mass : ℂ) • Matrix.vecMulVec target (star target) ∧ 0 ≤ mass ∧ mass ≤ 1 := by
  dsimp only
  let H := CSSOuterTree.node (measuredPaulisOfReport q) children
  obtain ⟨_, h0, h1, hd⟩ := H.correlated_ciphertext_density_below_threshold V s hs hNorm hLeaves K
    hKraus (retainedPauliResidual M q report) (retainedPauliResidual_contract M hM q report) aux
  refine ⟨?_, h0, h1⟩
  simp only [acceptedPaddedOuterRootBranch_eq_replay, signFrame_dyad]
  exact hd p

end QSampVerif.Distillation
