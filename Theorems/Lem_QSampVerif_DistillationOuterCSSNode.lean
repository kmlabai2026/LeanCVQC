import Theorems.Lem_QSampVerif_DistillationOuterResidual
import Theorems.Lem_QSampVerif_DistillationCiphertextTree

set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Reports (n : ℕ) := Fin 3 → Word n
private abbrev Copies (n : ℕ) := Fin 4 → Word n
private abbrev Key (n : ℕ) := Word n × Word n

/-- The raw common-frame measured amplitude before the decoder's postselection. -/
noncomputable def rawCSSBasis {n : ℕ} (ψ : Copies n → ℂ) (u : Word n) (r : Reports n) : ℂ :=
  binaryWalsh (fun y => ψ (Fin.cons u (Function.update r 1 y))) (r 1)

/-- Recover the premeasurement Pauli labels from the flattened postmeasurement-basis
label. The middle measured copy is in X, and the survivor is untouched. -/
def measuredPaulisOfReport {n : ℕ} (q : Key (3 * n)) : MeasuredPaulis n where
  x := ![0, trapBlock q.1 0, trapBlock q.2 1, trapBlock q.1 2]
  z := ![0, trapBlock q.2 0, trapBlock q.1 1, trapBlock q.2 2]
  x_survivor := rfl
  z_survivor := rfl

private theorem walsh_mul_left {n : ℕ} (f : Word n → ℂ) (c : ℂ) (v : Word n) :
    binaryWalsh (fun y => c * f y) v = c * binaryWalsh f v := by
  unfold binaryWalsh
  have he (y : Word n) : PauliBinary.sign (v ⬝ᵥ y) * (c * f y) =
      c * (PauliBinary.sign (v ⬝ᵥ y) * f y) := by ring
  simp only [he, ← Finset.mul_sum]
  ring

/-- The sign from exchanging the two Pauli components of the middle measured copy.
It is fixed by the twirled label. -/
def measuredPauliFrameSign {n : ℕ} (q : Key (3 * n)) : ℂ :=
  PauliBinary.sign (trapBlock q.2 1 ⬝ᵥ trapBlock q.1 1)

private theorem measuredPauliFrameSign_sq {n : ℕ} (q : Key (3 * n)) :
    measuredPauliFrameSign q * measuredPauliFrameSign q = 1 := by
  unfold measuredPauliFrameSign
  generalize h : trapBlock q.2 1 ⬝ᵥ trapBlock q.1 1 = b
  exact (by decide : ∀ b : ZMod 2, b + b = 0) b |> (fun hb => by
    rw [← PauliBinary.sign_add, hb, PauliBinary.sign_zero])

/-- A measured-basis Pauli projection is the raw physical CSS measurement after
the corresponding premeasurement Pauli, with a fixed global sign. -/
theorem rawCSSBasis_measuredPauli {n : ℕ} (q : Key (3 * n)) (ψ : Copies n → ℂ)
    (u : Word n) (r : Reports n) :
    let P := measuredPaulisOfReport q
    rawCSSBasis (pauliCopies P.x P.z ψ) u r =
      measuredPauliFrameSign q *
        (PauliBinary.sign (q.2 ⬝ᵥ (trapJoin r + q.1)) *
          rawCSSBasis ψ u (trapBlock (trapJoin r + q.1))) := by
  dsimp only
  let a : Reports n := trapBlock q.1
  let z : Reports n := trapBlock q.2
  let P := measuredPaulisOfReport q
  let c := PauliBinary.sign (z 0 ⬝ᵥ (r 0 + a 0)) * PauliBinary.sign (z 2 ⬝ᵥ (r 2 + a 2))
  let f := fun y => ψ (Fin.cons u (Function.update (r + a) 1 y))
  have hInput (y : Word n) :
      pauliCopies P.x P.z ψ (Fin.cons u (Function.update r 1 y)) =
        c * (PauliBinary.sign (a 1 ⬝ᵥ (y + z 1)) * f (y + z 1)) := by
    have he : Fin.cons u (Function.update r 1 y) + P.x =
        Fin.cons u (Function.update (r + a) 1 (y + z 1)) := by
      funext j
      fin_cases j <;> simp [P, measuredPaulisOfReport, a, z, Function.update, Fin.isValue]
      all_goals rfl
    have hu : Fin.cons u (Function.update (r + a) 1 (y + z 1)) = ![u, r 0 + a 0, y + z 1, r 2 + a 2] := by
      funext j
      fin_cases j <;> simp [Function.update, Fin.isValue]
      all_goals rfl
    have hV (i : Fin 4) :
        (Fin.cons u (Function.update r 1 y) : Copies n) i + P.x i =
          (![u, r 0 + a 0, y + z 1, r 2 + a 2] : Copies n) i :=
      by simpa only [Pi.add_apply] using congrFun (he.trans hu) i
    simp only [pauliCopies, hV, he, hu, Fin.prod_univ_four, f, c]
    change PauliBinary.sign ((0 : Word n) ⬝ᵥ u) *
      PauliBinary.sign (z 0 ⬝ᵥ (r 0 + a 0)) *
      PauliBinary.sign (a 1 ⬝ᵥ (y + z 1)) * PauliBinary.sign (z 2 ⬝ᵥ (r 2 + a 2)) *
      ψ ![u, r 0 + a 0, y + z 1, r 2 + a 2] = _
    simp only [zero_dotProduct, PauliBinary.sign_zero, one_mul]
    ring
  have hReport : trapBlock (trapJoin r + q.1) = r + a := by
    funext j
    change trapBlock (trapJoin r) j + trapBlock q.1 j = r j + a j
    rw [trapBlock_trapJoin]
  have hDot : q.2 ⬝ᵥ (trapJoin r + q.1) =
      z 0 ⬝ᵥ (r 0 + a 0) + z 1 ⬝ᵥ (r 1 + a 1) + z 2 ⬝ᵥ (r 2 + a 2) := by
    simp only [trap_dotProduct, show ∀ j, trapBlock (trapJoin r + q.1) j = (r + a) j from congrFun hReport]
    rfl
  unfold rawCSSBasis
  change binaryWalsh (fun y => pauliCopies P.x P.z ψ (Fin.cons u (Function.update r 1 y))) (r 1) = _
  simp only [hInput, walsh_mul_left, binaryWalsh_xz, hReport]
  rw [hDot]
  change c * (PauliBinary.sign (r 1 ⬝ᵥ z 1) * binaryWalsh f (r 1 + a 1)) =
    PauliBinary.sign (z 1 ⬝ᵥ a 1) *
      (PauliBinary.sign (z 0 ⬝ᵥ (r 0 + a 0) + z 1 ⬝ᵥ (r 1 + a 1) + z 2 ⬝ᵥ (r 2 + a 2)) *
        binaryWalsh f (r 1 + a 1))
  have hMid : PauliBinary.sign (r 1 ⬝ᵥ z 1) =
      PauliBinary.sign (z 1 ⬝ᵥ a 1) * PauliBinary.sign (z 1 ⬝ᵥ (r 1 + a 1)) := by
    rw [← PauliBinary.sign_add, dotProduct_add, dotProduct_comm (r 1) (z 1)]
    congr 1
    let t := z 1 ⬝ᵥ a 1
    let y := z 1 ⬝ᵥ r 1
    have ht : t + t = 0 := (by decide : ∀ b : ZMod 2, b + b = 0) t
    change y = t + (y + t)
    rw [show t + (y + t) = y + (t + t) by abel, ht, add_zero]
  rw [hMid]
  simp only [PauliBinary.sign_add, c]
  ring

private theorem measuredWordSlice_mulVec {m : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (y : Word m) (ψ : Word m × A → ℂ) (a : A) :
    (measuredWordSlice y *ᵥ ψ) a = ψ (y, a) := by
  change (∑ x : Word m × A, (if x.1 = y ∧ x.2 = a then (1 : ℂ) else 0) * ψ x) = _
  rw [Finset.sum_eq_single (y, a)]
  · simp
  · intro x _ hx
    have he : ¬ (x.1 = y ∧ x.2 = a) := fun h => hx (Prod.ext h.1 h.2)
    simp [he]
  · simp

open Classical in
/-- The fixed Pauli/retained-report branch of an arbitrary joint round acts by a
single residual matrix on the concrete accepted CSS-node output and untouched
input. The residual is shared across all plaintext refinements. -/
theorem retainedCSSNode_fromJointPauli {n : ℕ} {R S B : Type*} [Fintype S]
    (V : AddSubgroup (Word n)) (children : Fin 4 → Word n → ℂ) (spectator : S → ℂ)
    (M : Matrix (Word (3 * n) × (R × B)) (Word (3 * n) × (Word n × S)) ℂ)
    (q : Key (3 * n)) (report : R) (r : Reports n)
    (hAccept : r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V) :
    let P := measuredPaulisOfReport q
    let ψ := (fun x : Copies n => ∏ j : Fin 4, children j (x j)) ∘ transversalBackward
    let input := fun x : Word (3 * n) × (Word n × S) =>
      rawCSSBasis ψ x.2.1 (trapBlock x.1) * spectator x.2.2
    let K := (retainedDecodedPauliBranch (measuredPauliCoeff M) (trapJoin r) q).submatrix
      (fun b => (report, b)) id
    K *ᵥ input = measuredPauliFrameSign q •
      (retainedPauliResidual M q report *ᵥ (fun x : Word n × S =>
        acceptedNode V P children r x.1 * spectator x.2)) := by
  dsimp only
  let P := measuredPaulisOfReport q
  let ψ := (fun x : Copies n => ∏ j : Fin 4, children j (x j)) ∘ transversalBackward
  let input := fun x : Word (3 * n) × (Word n × S) =>
    rawCSSBasis ψ x.2.1 (trapBlock x.1) * spectator x.2.2
  let target := fun x : Word n × S => acceptedNode V P children r x.1 * spectator x.2
  let y := trapJoin r + q.1
  let phase := PauliBinary.sign (q.2 ⬝ᵥ y)
  let σ := measuredPauliFrameSign q
  have hNode (u : Word n) :
      acceptedNode V P children r u = σ * (phase * rawCSSBasis ψ u (trapBlock y)) := by
    unfold acceptedNode acceptedPhysicalCSS
    rw [if_pos hAccept]
    exact rawCSSBasis_measuredPauli q ψ u r
  have hInput : phase • (measuredWordSlice y *ᵥ input) = σ • target := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, measuredWordSlice_mulVec, input, target, hNode]
    simp only [← mul_assoc, show σ * σ = 1 from measuredPauliFrameSign_sq q, one_mul]
  rw [retainedDecodedPauliBranch_factor]
  let A := retainedPauliResidual M q report
  let C := measuredWordSlice (A := Word n × S) y
  change (phase • (A * C : Matrix B (Word (3 * n) × (Word n × S)) ℂ)) *ᵥ input =
    σ • (A *ᵥ target)
  calc
    _ = phase • (A *ᵥ (C *ᵥ input)) := by
      rw [Matrix.smul_mulVec]
      congr 1
      exact (Matrix.mulVec_mulVec _ _ _).symm
    _ = A *ᵥ (phase • (C *ᵥ input)) := (Matrix.mulVec_smul _ _ _).symm
    _ = _ := by rw [show phase • (C *ᵥ input) = σ • target from hInput, Matrix.mulVec_smul]

open Classical in
/-- At a cleaned node of the actual outer-history expansion, every plaintext
refinement shares one corrected residual operator. The residual acts on
arbitrary untouched data and only the scalar depends on the decoded refinement. -/
theorem retainedCSSNode_clean_outer {n : ℕ} {R S B : Type*} [Fintype S]
    (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0)
    (bad : Fin 4 → Bool) (hBad : parentBad bad = false)
    (children : Fin 4 → Word n → ℂ)
    (hClean : ∀ j, bad j = false → ∃ c : ℂ, children j = fun x => cssAmplitudes V s x * c)
    (spectator : S → ℂ)
    (M : Matrix (Word (3 * n) × (R × B)) (Word (3 * n) × (Word n × S)) ℂ)
    (q : Key (3 * n)) (report : R) (r : Reports n)
    (hAccept : r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V) :
    let P := measuredPaulisOfReport q
    let byproduct := replacementLabels (selectedBadChild bad) P.x P.z
    let ψ := (fun x : Copies n => ∏ j : Fin 4, children j (x j)) ∘ transversalBackward
    let input := fun x : Word (3 * n) × (Word n × S) =>
      rawCSSBasis ψ x.2.1 (trapBlock x.1) * spectator x.2.2
    let K := (retainedDecodedPauliBranch (measuredPauliCoeff M) (trapJoin r) q).submatrix
      (fun b => (report, b)) id
    let residual := retainedPauliResidual M q report
    K *ᵥ input = (measuredPauliFrameSign q * acceptedNodeScalar V s P bad children r) •
      (residual *ᵥ rootPad byproduct (fun x : Word n × S => cssAmplitudes V s x.1 * spectator x.2)) := by
  dsimp only
  rw [retainedCSSNode_fromJointPauli V children spectator M q report r hAccept]
  let P := measuredPaulisOfReport q
  let b := replacementLabels (selectedBadChild bad) P.x P.z
  let c := acceptedNodeScalar V s P bad children r
  have hOutput : (fun x : Word n × S => acceptedNode V P children r x.1 * spectator x.2) =
      c • rootPad b (fun x : Word n × S => cssAmplitudes V s x.1 * spectator x.2) := by
    funext x
    rw [acceptedNode_clean_factor V s hs P bad children hBad hClean r x.1]
    simp only [c, b, rootPad, cssWithPauli, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hOutput, Matrix.mulVec_smul, smul_smul]

end QSampVerif.Distillation
