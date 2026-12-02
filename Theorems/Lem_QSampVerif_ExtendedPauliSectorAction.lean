import Theorems.Lem_QSampVerif_ExtendedPauliSectorBasis
import Theorems.Lem_QSampVerif_ExtendedPauliFlag

set_option autoImplicit false

namespace QSampVerif.ExtendedPauli

open scoped Matrix

private abbrev OriginalBasis (n : ℕ) (A : Type*) := (ExtendedPauli n × ExtendedPauli n) × A

private abbrev matrixProduct {R I C : Type*} [Fintype I]
    (L : Matrix R I ℂ) (M : Matrix I C ℂ) : Matrix R C ℂ :=
  @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid L M

local infixl:70 " *ₘ " => matrixProduct

private theorem matrixProduct_assoc {R I C B : Type*} [Fintype I] [Fintype C]
    (L : Matrix R I ℂ) (M : Matrix I C ℂ) (N : Matrix C B ℂ) :
    L *ₘ M *ₘ N = L *ₘ (M *ₘ N) := Matrix.mul_assoc L M N

private theorem matrixProduct_one {R C : Type*} [Fintype C] [DecidableEq C]
    (L : Matrix R C ℂ) : L *ₘ 1 = L := Matrix.mul_one _

private theorem one_matrixProduct {R C : Type*} [Fintype R] [DecidableEq R]
    (L : Matrix R C ℂ) : 1 *ₘ L = L := Matrix.one_mul _

private theorem matrixProduct_neg {R I C : Type*} [Fintype I]
    (L : Matrix R I ℂ) (M : Matrix I C ℂ) : L *ₘ -M = -(L *ₘ M) := Matrix.mul_neg _ _

private theorem neg_matrixProduct {R I C : Type*} [Fintype I]
    (L : Matrix R I ℂ) (M : Matrix I C ℂ) : -L *ₘ M = -(L *ₘ M) := Matrix.neg_mul _ _

private theorem matrixProduct_adjoint {R I C : Type*} [Fintype I]
    (L : Matrix R I ℂ) (M : Matrix I C ℂ) : (L *ₘ M)ᴴ = Mᴴ *ₘ Lᴴ := Matrix.conjTranspose_mul _ _

private theorem matrixProduct_sub {R I C : Type*} [Fintype I]
    (L : Matrix R I ℂ) (M N : Matrix I C ℂ) : L *ₘ (M - N) = L *ₘ M - L *ₘ N := Matrix.mul_sub _ _ _

private theorem matrixProduct_trace_comm {R I : Type*} [Fintype R] [Fintype I]
    (L : Matrix R I ℂ) (M : Matrix I R ℂ) : (L *ₘ M).trace = (M *ₘ L).trace :=
  Matrix.trace_mul_comm _ _

variable {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]

private noncomputable abbrev J : Matrix (OriginalBasis n A) (MinusBasis n A) ℂ := minusBasisEmbedding

private noncomputable abbrev P : Matrix (OriginalBasis n A) (OriginalBasis n A) ℂ :=
  groupDilationMinusSector (central n 2)

private theorem minusSector_mul_embedding : (P (n := n) (A := A)) *ₘ J = J := by
  have hj : (J (n := n) (A := A)) *ₘ Jᴴ = P := minusBasisEmbedding_projection
  have hi : (J (n := n) (A := A))ᴴ *ₘ J = 1 := minusBasisEmbedding_isometry
  rw [← hj, matrixProduct_assoc, hi, matrixProduct_one]

/-- The ordinary group action restricted to the explicit central-minus basis. -/
noncomputable def minusSectorAction (g : ExtendedPauli n) : Matrix (MinusBasis n A) (MinusBasis n A) ℂ :=
  Jᴴ *ₘ (groupDilationAction g *ₘ J)

theorem minusSectorAction_intertwine (g : ExtendedPauli n) :
    groupDilationAction g *ₘ (J (n := n) (A := A)) = J *ₘ minusSectorAction g := by
  have hp : (J (n := n) (A := A)) *ₘ Jᴴ = P := minusBasisEmbedding_projection
  have hComm : (P (n := n) (A := A)) *ₘ groupDilationAction g = groupDilationAction g *ₘ P :=
    groupDilationMinusSector_commutes (central n 2) g (central_commutes 2 g)
  unfold minusSectorAction
  rw [← matrixProduct_assoc J, hp, ← matrixProduct_assoc P, hComm, matrixProduct_assoc,
    minusSector_mul_embedding]

theorem minusSectorAction_one : (minusSectorAction (A := A) (1 : ExtendedPauli n)) = 1 := by
  unfold minusSectorAction
  rw [groupDilationAction_one, one_matrixProduct]
  exact minusBasisEmbedding_isometry

private theorem regular_matrixProduct (g h : ExtendedPauli n) :
    (groupDilationAction (g * h) : Matrix (OriginalBasis n A) _ ℂ) =
      groupDilationAction g *ₘ groupDilationAction h := groupDilationAction_mul g h

theorem minusSectorAction_mul (g h : ExtendedPauli n) :
    minusSectorAction (A := A) (g * h) = minusSectorAction g *ₘ minusSectorAction h := by
  unfold minusSectorAction
  rw [regular_matrixProduct, matrixProduct_assoc (groupDilationAction g)]
  nth_rw 1 [minusSectorAction_intertwine (A := A) h]
  simp only [minusSectorAction, matrixProduct_assoc]

/-- This is a genuine representation, including every group element. -/
noncomputable def minusSectorRepresentation : ExtendedPauli n →* Matrix (MinusBasis n A) (MinusBasis n A) ℂ where
  toFun := minusSectorAction
  map_one' := minusSectorAction_one
  map_mul' := minusSectorAction_mul

theorem minusSectorAction_adjoint (g : ExtendedPauli n) :
    (minusSectorAction (A := A) g)ᴴ = minusSectorAction g⁻¹ := by
  simp only [minusSectorAction, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    groupDilationAction_adjoint, Matrix.mul_assoc]

theorem minusSectorAction_centralTwo :
    (minusSectorAction (A := A) (central n 2)) = -1 := by
  let R : Matrix (OriginalBasis n A) (OriginalBasis n A) ℂ := groupDilationAction (central n 2)
  have hR : R *ₘ R = 1 := by
    dsimp only [R]
    rw [← regular_matrixProduct, central_two_squared, groupDilationAction_one]
  have hRP : R *ₘ P = -P := by
    change R *ₘ ((1 / 2 : ℂ) • (1 - R)) = -((1 / 2 : ℂ) • (1 - R))
    simp only [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hR]
    module
  have hRJ : R *ₘ J = -J := by
    have hPJ : (P (n := n) (A := A)) *ₘ J = J := minusSector_mul_embedding
    calc
      _ = R *ₘ (P *ₘ J) := by rw [hPJ]
      _ = (R *ₘ P) *ₘ J := (matrixProduct_assoc _ _ _).symm
      _ = _ := by rw [hRP, neg_matrixProduct, hPJ]
  change Jᴴ *ₘ (R *ₘ J) = -1
  rw [hRJ, matrixProduct_neg]
  exact congrArg Neg.neg (minusBasisEmbedding_isometry (n := n) (A := A))

/-- The explicit flag extractor now applies directly to the signed regular
representation obtained by the stability construction. -/
noncomputable def minusSectorFlagExtract :
    Matrix (Bool × ((Fin n → ZMod 2) × MinusBasis n A)) (MinusBasis n A) ℂ :=
  flaggedExtract minusSectorRepresentation minusSectorAction_adjoint minusSectorAction_centralTwo

theorem minusSectorFlagExtract_isometry :
    (minusSectorFlagExtract (n := n) (A := A))ᴴ *ₘ minusSectorFlagExtract (n := n) (A := A) = 1 :=
  flaggedExtract_isometry _ _ _

/-- The central support proof permits the stability map to be expressed
directly in the smaller basis. -/
noncomputable def minusSectorDilation (f : (Fin n → ExtendedPauliLetter) → Matrix A A ℂ) :
    Matrix (MinusBasis n A) A ℂ := Jᴴ *ₘ groupDilation (phaseExtend f)

theorem minusSectorDilation_embed (f : (Fin n → ExtendedPauliLetter) → Matrix A A ℂ) :
    J *ₘ minusSectorDilation f = groupDilation (phaseExtend f) := by
  have hProj : (J (n := n) (A := A)) *ₘ Jᴴ = P := minusBasisEmbedding_projection
  unfold minusSectorDilation
  rw [← matrixProduct_assoc J, hProj]
  exact groupDilationMinusSector_fixes _ _ (phaseExtend_sign f)

theorem minusSectorDilation_isometry (f : (Fin n → ExtendedPauliLetter) → Matrix A A ℂ)
    (hf : ∀ w, (f w)ᴴ * f w = 1) : (minusSectorDilation f)ᴴ *ₘ minusSectorDilation f = 1 := by
  let V := minusSectorDilation f
  have hJ : (J (n := n) (A := A))ᴴ *ₘ J = 1 := minusBasisEmbedding_isometry
  calc
    Vᴴ *ₘ V = Vᴴ *ₘ ((Jᴴ *ₘ J) *ₘ V) := by rw [hJ, one_matrixProduct]
    _ = (J *ₘ V)ᴴ *ₘ (J *ₘ V) := by simp only [matrixProduct_adjoint, matrixProduct_assoc]
    _ = (groupDilation (phaseExtend f))ᴴ *ₘ groupDilation (phaseExtend f) := by
      rw [show J *ₘ V = groupDilation (phaseExtend f) from minusSectorDilation_embed f]
    _ = 1 := (phaseExtendedDilation f hf).1

private theorem refMass_embedded (ρ : Matrix A A ℂ) (W : Matrix (MinusBasis n A) A ℂ) :
    refMass ρ (J *ₘ W) = refMass ρ W := by
  have hJ : (J (n := n) (A := A))ᴴ *ₘ J = 1 := minusBasisEmbedding_isometry
  change (((J *ₘ W) *ₘ ρ) *ₘ (J *ₘ W)ᴴ).trace.re = (W *ₘ ρ *ₘ Wᴴ).trace.re
  have hEq : (J *ₘ W) *ₘ ρ *ₘ (J *ₘ W)ᴴ = (J *ₘ (W *ₘ ρ *ₘ Wᴴ)) *ₘ Jᴴ := by
    simp only [matrixProduct_adjoint, matrixProduct_assoc]
  rw [hEq, matrixProduct_trace_comm (J *ₘ (W *ₘ ρ *ₘ Wᴴ)),
    ← matrixProduct_assoc Jᴴ J, hJ, one_matrixProduct]

/-- Expressing the dilation in the signed regular representation preserves
the exact average multiplication defect on every input density. -/
theorem minusSectorDilation_intertwining_mass
    (f : (Fin n → ExtendedPauliLetter) → Matrix A A ℂ) (g : ExtendedPauli n) (ρ : Matrix A A ℂ) :
    refMass ρ (minusSectorDilation f *ₘ phaseExtend f g -
      minusSectorAction g *ₘ minusSectorDilation f) =
      (Fintype.card (ExtendedPauli n) : ℝ)⁻¹ *
        ∑ h, refMass ρ (phaseExtend f h *ₘ phaseExtend f g - phaseExtend f (h * g)) := by
  let V := minusSectorDilation f
  have hEmbed : J *ₘ V = groupDilation (phaseExtend f) := minusSectorDilation_embed f
  have hError :
      J *ₘ (V *ₘ phaseExtend f g - minusSectorAction g *ₘ V) =
        groupDilation (phaseExtend f) *ₘ phaseExtend f g -
          groupDilationAction g *ₘ groupDilation (phaseExtend f) := by
    rw [matrixProduct_sub, ← matrixProduct_assoc J V, ← matrixProduct_assoc J (minusSectorAction g),
      ← minusSectorAction_intertwine g, matrixProduct_assoc (groupDilationAction g), hEmbed]
  change refMass ρ (V *ₘ phaseExtend f g - minusSectorAction g *ₘ V) = _
  rw [← refMass_embedded ρ, hError]
  exact groupDilation_intertwining_mass (phaseExtend f) g ρ

end QSampVerif.ExtendedPauli
