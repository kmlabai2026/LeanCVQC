import Theorems.Lem_QSampVerif_HNNativePreparationProjector
import Theorems.Lem_QSampVerif_HNNativeResponsePlacement

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

abbrev MinusTag (n : ℕ) := (Bool × (Fin n → ExtendedPauliLetter)) × ExtendedPauli n

/-- Lift a matrix on the two group tags by the identity on its entire body. -/
noncomputable def tagBlock (A : Type*) [DecidableEq A] {I J : Type*} (M : Matrix I J ℂ) :
    Matrix (I × A) (J × A) ℂ :=
  Matrix.blockDiagonal (fun _ : A => M)

private def unitBody {I J : Type*} (M : Matrix (I × Unit) (J × Unit) ℂ) : Matrix I J ℂ :=
  M.submatrix (fun i => (i, ())) (fun j => (j, ()))

private theorem unitBody_add {I J : Type*} (M N : Matrix (I × Unit) (J × Unit) ℂ) :
    unitBody (M + N) = unitBody M + unitBody N := rfl

private theorem unitBody_smul {I J : Type*} (c : ℂ) (M : Matrix (I × Unit) (J × Unit) ℂ) :
    unitBody (c • M) = c • unitBody M := rfl

private theorem unitBody_one {I : Type*} [DecidableEq I] : unitBody (1 : Matrix (I × Unit) (I × Unit) ℂ) = 1 := by
  ext i j
  simp [unitBody, Matrix.one_apply]

private theorem tagBlock_mul {A I J R : Type*} [Fintype A] [DecidableEq A] [Fintype J]
    (M : Matrix I J ℂ) (N : Matrix J R ℂ) :
    tagBlock A M * tagBlock A N = tagBlock A (M * N) := by
  rw [tagBlock, tagBlock, ← Matrix.blockDiagonal_mul]
  rfl

private theorem tagBlock_adjoint {A I J : Type*} [DecidableEq A] (M : Matrix I J ℂ) :
    (tagBlock A M)ᴴ = tagBlock A Mᴴ := by
  simp only [tagBlock, Matrix.blockDiagonal_conjTranspose]

private theorem tagBlock_add {A I J : Type*} [DecidableEq A] (M N : Matrix I J ℂ) :
    tagBlock A (M + N) = tagBlock A M + tagBlock A N := by
  ext x y
  simp only [tagBlock, Matrix.blockDiagonal_apply, Matrix.add_apply]
  split <;> simp

private theorem tagBlock_smul {A I J : Type*} [DecidableEq A] (c : ℂ) (M : Matrix I J ℂ) :
    tagBlock A (c • M) = c • tagBlock A M := by
  ext x y
  simp only [tagBlock, Matrix.blockDiagonal_apply, Matrix.smul_apply]
  split <;> simp

private theorem tagBlock_unitCombination {A I J : Type*} [DecidableEq A] (c d : ℂ)
    (M N : Matrix (I × Unit) (J × Unit) ℂ) :
    tagBlock A (unitBody (c • (M + d • N))) = c • (tagBlock A (unitBody M) + d • tagBlock A (unitBody N)) := by
  simp only [unitBody_add, unitBody_smul, tagBlock_smul, tagBlock_add]

private theorem unitBody_tagBlock {I J : Type*} (M : Matrix I J ℂ) :
    unitBody (tagBlock Unit M) = M := by
  ext x y
  simp [tagBlock, unitBody, Matrix.blockDiagonal_apply]

private theorem minusBasisEmbedding_block {n : ℕ} {A : Type*} [DecidableEq A] :
    (minusBasisEmbedding (n := n) (A := A)) =
      tagBlock A (unitBody (minusBasisEmbedding (n := n) (A := Unit))) := by
  ext ⟨q, a⟩ ⟨r, b⟩
  by_cases he : a = b <;>
    simp [minusBasisEmbedding, minusBasisSplit, unitBody, tagBlock, Matrix.blockDiagonal_apply, he]

private theorem groupDilationAction_block {n : ℕ} {A : Type*} [DecidableEq A] (g : ExtendedPauli n) :
    (groupDilationAction (A := A) g) = tagBlock A (unitBody (groupDilationAction (A := Unit) g)) := by
  ext ⟨⟨x, y⟩, a⟩ ⟨⟨u, v⟩, b⟩
  by_cases he : a = b <;>
    simp [groupDilationAction_entry, unitBody, tagBlock, Matrix.blockDiagonal_apply, he]

private theorem minusSectorAction_block {n : ℕ} {A : Type} [Fintype A] [DecidableEq A]
    (g : ExtendedPauli n) :
    (minusSectorAction (A := A) g) = tagBlock A (unitBody (minusSectorAction (A := Unit) g)) := by
  let J := unitBody (minusBasisEmbedding (n := n) (A := Unit))
  let U := unitBody (groupDilationAction (A := Unit) g)
  have hFact (B : Type) [Fintype B] [DecidableEq B] :
      minusSectorAction (A := B) g = tagBlock B (Jᴴ * (U * J)) := by
    change (minusBasisEmbedding (A := B))ᴴ * (groupDilationAction g * minusBasisEmbedding) = _
    rw [minusBasisEmbedding_block (A := B), groupDilationAction_block (A := B),
      tagBlock_adjoint, tagBlock_mul, tagBlock_mul]
  rw [hFact A, hFact Unit, unitBody_tagBlock]

/-- The finite group operators leave their body index untouched. This exact
calculation also handles the represented F and G linear combinations. -/
theorem canonicalAxisParity_block {A : Type} [Fintype A] [DecidableEq A] (w : Axis) (i : Fin 9) :
    canonicalAxisParity (A := A) w (coordinateMask i) =
      tagBlock A (unitBody (canonicalAxisParity (A := Unit) w (coordinateMask i))) := by
  have hPauli (a : Axis) (ha : a ≠ F ∧ a ≠ G) :
      canonicalAxisParity (A := A) a (coordinateMask i) =
        tagBlock A (unitBody (canonicalAxisParity (A := Unit) a (coordinateMask i))) := by
    rw [canonicalAxisParity_pauli (A := A) _ _ ha, canonicalAxisParity_pauli (A := Unit) _ _ ha,
      minusSectorAction_block]
  have hDiag (b : Bool) :
      canonicalAxisParity (A := A) (if b then G else F) (coordinateMask i) =
        tagBlock A (unitBody (canonicalAxisParity (A := Unit) (if b then G else F) (coordinateMask i))) := by
    rw [canonicalParity_diagonalAxis (A := A) i b, canonicalParity_diagonalAxis (A := Unit) i b,
      hPauli Y (by decide), hPauli X (by decide)]
    exact (tagBlock_unitCombination _ _ _ _).symm
  have hw : w = X ∨ w = Y ∨ w = Z ∨ w = F ∨ w = G :=
    (by decide : ∀ w : Axis, w = X ∨ w = Y ∨ w = Z ∨ w = F ∨ w = G) w
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact hPauli X (by decide)
  · exact hPauli Y (by decide)
  · exact hPauli Z (by decide)
  · exact hDiag false
  · exact hDiag true

theorem tagBlock_mulVec {A I J : Type*} [Fintype A] [DecidableEq A] [Fintype J]
    (M : Matrix I J ℂ) (ψ : J × A → ℂ) (i : I) (a : A) :
    (tagBlock A M *ᵥ ψ) (i, a) = (M *ᵥ fun j => ψ (j, a)) i := by
  simp only [tagBlock, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply,
    ite_mul, zero_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp

private theorem tagBlock_one {A I : Type*} [DecidableEq A] [DecidableEq I] :
    tagBlock A (1 : Matrix I I ℂ) = 1 := by
  change Matrix.blockDiagonal (1 : A → Matrix I I ℂ) = 1
  rw [Matrix.blockDiagonal_one]

private theorem tagBlock_unitProjection {A I : Type*} [DecidableEq A] [DecidableEq I]
    (M : Matrix (I × Unit) (I × Unit) ℂ) (v : Bool) :
    controlProjection (tagBlock A (unitBody M)) v = tagBlock A (unitBody (controlProjection M v)) := by
  simp only [controlProjection, unitBody_add, unitBody_smul, unitBody_one, tagBlock_smul, tagBlock_add, tagBlock_one]

/-- The full good projector and its complement operate only on the group
tags and preserve arbitrary spectator fibers of the source state. -/
theorem canonicalPreparationProjector_mulVec_body {A : Type} [Fintype A] [DecidableEq A]
    (axes : Fin 9 → Axis) (lab : Str) (ψ : MinusBasis 9 A → ℂ) (i : MinusTag 9) (a : A) :
    (canonicalPreparationProjector A axes lab *ᵥ ψ) (i, a) =
      (unitBody (canonicalPreparationProjector Unit axes lab) *ᵥ fun j => ψ (j, a)) i := by
  let U (i : Fin 9) := unitBody (preparationCoordinateEffect Unit axes lab i)
  have hSite (i : Fin 9) : preparationCoordinateEffect A axes lab i = tagBlock A (U i) := by
    simp only [U, preparationCoordinateEffect, canonicalMixedParity_coordinate]
    rw [canonicalAxisParity_block (A := A) (axes i) i, tagBlock_unitProjection]
  have hProduct (B : Type) [Fintype B] [DecidableEq B] (l : List (Fin 9))
      (h : ∀ i, preparationCoordinateEffect B axes lab i = tagBlock B (U i)) :
      projectorProduct (preparationCoordinateEffect B axes lab) l = tagBlock B (projectorProduct U l) := by
    induction l with
    | nil => exact tagBlock_one.symm
    | cons i l ih => simp only [projectorProduct, h i, ih, tagBlock_mul]
  have hU (i : Fin 9) : preparationCoordinateEffect Unit axes lab i = tagBlock Unit (U i) := by
    ext ⟨p, a⟩ ⟨q, b⟩
    cases a
    cases b
    simp [tagBlock, U, unitBody, Matrix.blockDiagonal_apply]
  unfold canonicalPreparationProjector
  rw [hProduct A _ hSite, hProduct Unit _ hU, unitBody_tagBlock, tagBlock_mulVec]

/-- The signed dilation of a placed native response keeps the original
spectator value and performs the smaller dilation on each of its fibers. -/
theorem sourceSignedDilation_place_body {k d : ℕ} (e : Fin k ↪ Fin d) (B : RoundStep k)
    (anchor : Fin 9) (ψ : QState d) (i : MinusTag 9) (a : Qubits k) (t : PayloadSpectators e) :
    (sourceSignedDilation (placeSourceRound e B) anchor *ᵥ ψ) (i, (wireSubsetBasisEquiv e).symm (a, t)) =
      (sourceSignedDilation B anchor *ᵥ (fun y => ψ ((wireSubsetBasisEquiv e).symm (y, t)))) (i, a) := by
  let q := (wireSubsetBasisEquiv e).symm (a, t)
  let v : QState k := fun y => ψ ((wireSubsetBasisEquiv e).symm (y, t))
  let G := ExtendedPauli 9 × ExtendedPauli 9
  let J := unitBody (minusBasisEmbedding (n := 9) (A := Unit))
  have hDilation (n : ℕ) (C : RoundStep n) : sourceSignedDilation C anchor =
      tagBlock (Qubits n) Jᴴ * groupDilation (compiledPauliMatrix C anchor) := by
    change (minusBasisEmbedding (n := 9) (A := Qubits n))ᴴ * groupDilation (compiledPauliMatrix C anchor) = _
    rw [minusBasisEmbedding_block (A := Qubits n), tagBlock_adjoint]
  have hGroup (p : G) :
      (groupDilation (compiledPauliMatrix (placeSourceRound e B) anchor) *ᵥ ψ) (p, q) =
        (groupDilation (compiledPauliMatrix B anchor) *ᵥ v) (p, a) := by
    rcases p with ⟨g, h⟩
    rw [groupDilation_mulVec_entry, groupDilation_mulVec_entry, placeSourceRound_pauliMatrix,
      NativeFirstSuccess.embedOp_mulVec_fiber]
    simp only [q, v, payload_split_data, payload_split_replace, Matrix.mulVec, dotProduct]
  simp only [hDilation, ← Matrix.mulVec_mulVec, tagBlock_mulVec]
  change (_ *ᵥ fun p : G => (groupDilation (compiledPauliMatrix (placeSourceRound e B) anchor) *ᵥ ψ) (p, q)) i =
    (_ *ᵥ fun p : G => (groupDilation (compiledPauliMatrix B anchor) *ᵥ v) (p, a)) i
  simp only [hGroup]

end QSampVerif.HNTest.NativeLabel
