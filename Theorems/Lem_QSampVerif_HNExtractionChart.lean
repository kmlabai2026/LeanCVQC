import Theorems.Lem_QSampVerif_ExtendedPauliCanonicalChart
import Theorems.Lem_QSampVerif_HNCanonicalCoordinates
import Theorems.Lem_QSampVerif_SourceBankOperators

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 1500000

namespace QSampVerif.HNTest

open QAlgorithms ExtendedPauli PauliBinary
open scoped Matrix

abbrev ChartWord (k : ℕ) := Fin k → ZMod 2
abbrev ChartOutput (k : ℕ) (A : Type*) := Qubits k × (Bool × (ChartWord k × A))

def extractionChartIndex (k : ℕ) (A : Type*) :
    ChartOutput k A ≃ (ChartWord k × (Bool × (ChartWord k × A))) where
  toFun x := (x.2.2.1, x.2.1, (bitsEquiv k).symm x.1, x.2.2.2)
  invFun x := (bitsEquiv k x.2.2.1, x.2.1, x.1, x.2.2.2)
  left_inv := by
    rintro ⟨x, b, s, j⟩
    exact congrArg (fun y => (y, b, s, j)) ((bitsEquiv k).apply_symm_apply x)
  right_inv := by
    rintro ⟨s, b, x, j⟩
    exact congrArg (fun y => (s, b, y, j)) ((bitsEquiv k).symm_apply_apply x)

/-- Arrange the data, conjugation flag, and remaining registers of the
exact binary Pauli extraction in the paper's output order. -/
noncomputable def sourceChart {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (ρ : ExtendedPauli k →* Matrix A A ℂ) (hAdj : ∀ g, (ρ g)ᴴ = ρ g⁻¹)
    (hCenter : ρ (central k 2) = -1) : Matrix (ChartOutput k A) A ℂ :=
  Matrix.of fun x j => signFlaggedExtract ρ hAdj hCenter (extractionChartIndex k A x) j

theorem sourceChart_isometry {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (ρ : ExtendedPauli k →* Matrix A A ℂ) (hAdj : ∀ g, (ρ g)ᴴ = ρ g⁻¹)
    (hCenter : ρ (central k 2) = -1) :
    (sourceChart ρ hAdj hCenter)ᴴ *ₘ sourceChart ρ hAdj hCenter = 1 := by
  let E : Matrix (ChartWord k × (Bool × (ChartWord k × A))) A ℂ := signFlaggedExtract ρ hAdj hCenter
  ext i j
  let f (x : ChartWord k × (Bool × (ChartWord k × A))) := star (E x i) * E x j
  change (∑ x, f (extractionChartIndex k A x)) = _
  exact (Equiv.sum_comp (extractionChartIndex k A) f).trans
    (congrFun (congrFun (signFlaggedExtract_isometry ρ hAdj hCenter) i) j)

private theorem sourceChart_mulVec {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (ρ : ExtendedPauli k →* Matrix A A ℂ) (hAdj : ∀ g, (ρ g)ᴴ = ρ g⁻¹)
    (hCenter : ρ (central k 2) = -1) (z : A → ℂ) (s y : ChartWord k) (b : Bool) (j : A) :
    (sourceChart ρ hAdj hCenter).mulVec z (bitsEquiv k y, b, s, j) =
      (signFlaggedExtract ρ hAdj hCenter).mulVec z (s, b, y, j) := by
  unfold Matrix.mulVec dotProduct
  simp only [sourceChart, Matrix.of_apply, extractionChartIndex, Equiv.coe_fn_mk, Equiv.symm_apply_apply]

private theorem bitsEquiv_add_site {k : ℕ} (y : ChartWord k) (i : Fin k) :
    bitsEquiv k (y + Pi.single i 1) = Function.update (bitsEquiv k y) i (!(bitsEquiv k y i)) := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [Function.update_self]
    change decide ((y i + (Pi.single i 1 : ChartWord k) i) = 1) = !(decide (y i = 1))
    rw [Pi.single_eq_same]
    have h (u : ZMod 2) : u = 0 ∨ u = 1 := by decide +revert
    rcases h (y i) with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  · simp [bitsEquiv_apply, bitsOfZMod, Pi.add_apply, hj]

noncomputable def localCanonicalAxis (w : Axis) : Matrix Bool Bool ℂ :=
  ![pauliX, pauliY, pauliZ, sourceAxisF, sourceAxisG] w

private theorem sourceBranchEntry_offDiag {w : Axis} (h : w = Z) (b z : Bool) :
    sourceBranchEntry b (localCanonicalAxis w) z (!z) = 0 := by
  subst w
  cases b <;> cases z <;> simp [sourceBranchEntry, localCanonicalAxis, Z, pauliZ]

private theorem sourceBranchEntry_diag {w : Axis} (h : w ≠ Z) (b z : Bool) :
    sourceBranchEntry b (localCanonicalAxis w) z z = 0 := by
  fin_cases w
  all_goals first | exact (h rfl).elim |
    (cases b <;> cases z <;> simp [sourceBranchEntry, localCanonicalAxis, sourceAxisF, sourceAxisG, pauliX, pauliY])

noncomputable def sourceAxisSite (k : ℕ) (A : Type*) [DecidableEq A] (i : Fin k) (w : Axis) :
    Matrix (ChartOutput k A) (ChartOutput k A) ℂ :=
  sourceFlaggedOperator (ChartWord k × A) (fun b =>
    sourceSite i (if b then (localCanonicalAxis w).map star else localCanonicalAxis w))

private theorem sourceAxisSite_mulVec {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (i : Fin k) (w : Axis) (ψ : ChartOutput k A → ℂ) (y : ChartWord k) (b : Bool) (s : ChartWord k) (j : A) :
    (sourceAxisSite k A i w).mulVec ψ (bitsEquiv k y, b, s, j) =
      let x := bitsEquiv k y
      if w = Z then sourceBranchEntry b (localCanonicalAxis w) (x i) (x i) * ψ (x, b, s, j)
      else sourceBranchEntry b (localCanonicalAxis w) (x i) (!(x i)) * ψ (bitsEquiv k (y + Pi.single i 1), b, s, j) := by
  let x := bitsEquiv k y
  unfold sourceAxisSite
  rw [sourceFlaggedOperator_mulVec, sourceSite_mulVec]
  change (∑ v : Bool, (if b then (localCanonicalAxis w).map star else localCanonicalAxis w) (x i) v *
      ψ (Function.update x i v, b, s, j)) =
    if w = Z then sourceBranchEntry b (localCanonicalAxis w) (x i) (x i) * ψ (x, b, s, j)
    else sourceBranchEntry b (localCanonicalAxis w) (x i) (!(x i)) * ψ (bitsEquiv k (y + Pi.single i 1), b, s, j)
  have hEntry (v : Bool) :
      (if b then (localCanonicalAxis w).map star else localCanonicalAxis w) (x i) v =
        sourceBranchEntry b (localCanonicalAxis w) (x i) v := by cases b <;> rfl
  simp only [hEntry]
  by_cases hw : w = Z
  · have hz : sourceBranchEntry b (localCanonicalAxis w) (x i) (!(x i)) = 0 :=
      sourceBranchEntry_offDiag hw b (x i)
    have hu : Function.update x i (x i) = x := Function.update_eq_self _ _
    rw [if_pos hw, Fintype.sum_bool]
    cases hx : x i <;>
      (try simp only [hx, Bool.not_false, Bool.not_true] at hz hu) <;>
      simp only [hz, hu, zero_mul, zero_add, add_zero]
  · have hz : sourceBranchEntry b (localCanonicalAxis w) (x i) (x i) = 0 :=
      sourceBranchEntry_diag hw b (x i)
    rw [if_neg hw, bitsEquiv_add_site, Fintype.sum_bool]
    change _ = sourceBranchEntry b (localCanonicalAxis w) (x i) (!(x i)) *
      ψ (Function.update x i (!(x i)), b, s, j)
    cases hx : x i <;>
      (try simp only [hx] at hz) <;>
      simp only [Bool.not_false, Bool.not_true, hz, zero_mul, zero_add, add_zero]

private noncomputable abbrev canonicalAxisRepresentation (k : ℕ) (A : Type*) [Fintype A] [DecidableEq A] :
    ExtendedPauli k →* Matrix (MinusBasis k A) (MinusBasis k A) ℂ := minusSectorRepresentation

private theorem canonicalAxisAdjoint (k : ℕ) (A : Type*) [Fintype A] [DecidableEq A] (g : ExtendedPauli k) :
    ((canonicalAxisRepresentation k A) g)ᴴ = (canonicalAxisRepresentation k A) g⁻¹ := minusSectorAction_adjoint g

private theorem canonicalAxisCentral (k : ℕ) (A : Type*) [Fintype A] [DecidableEq A] :
    (canonicalAxisRepresentation k A) (central k 2) = -1 := minusSectorAction_centralTwo

private theorem canonicalAxisRepresentation_apply (k : ℕ) (A : Type*) [Fintype A] [DecidableEq A] (g : ExtendedPauli k) :
    canonicalAxisRepresentation k A g = minusSectorAction g := rfl

noncomputable def sourceCanonicalChart (k : ℕ) (A : Type*) [Fintype A] [DecidableEq A] :
    Matrix (ChartOutput k (MinusBasis k A)) (MinusBasis k A) ℂ :=
  sourceChart (canonicalAxisRepresentation k A) (canonicalAxisAdjoint k A) (canonicalAxisCentral k A)

theorem sourceCanonicalChart_isometry (k : ℕ) (A : Type*) [Fintype A] [DecidableEq A] :
    (sourceCanonicalChart k A)ᴴ *ₘ sourceCanonicalChart k A = 1 :=
  sourceChart_isometry _ _ _

/-- Each corrected represented coordinate is literally the corresponding
physical axis on the extracted data bit, in its conjugation sector. -/
theorem sourceCanonicalChart_coordinate {A : Type*} [Fintype A] [DecidableEq A] (w : Axis) (i : Fin 9) :
    sourceCanonicalChart 9 A *ₘ canonicalAxisParity w (coordinateMask i) =
      sourceAxisSite 9 (MinusBasis 9 A) i w *ₘ sourceCanonicalChart 9 A := by
  let ρ : ExtendedPauli 9 →* Matrix (MinusBasis 9 A) (MinusBasis 9 A) ℂ := canonicalAxisRepresentation 9 A
  have hAdj (g : ExtendedPauli 9) : (ρ g)ᴴ = ρ g⁻¹ := canonicalAxisAdjoint 9 A g
  have hCenter : ρ (central 9 2) = -1 := canonicalAxisCentral 9 A
  have hr (g : ExtendedPauli 9) : minusSectorAction (A := A) g = ρ g := (canonicalAxisRepresentation_apply 9 A g).symm
  apply Matrix.mulVec_injective
  funext ψ r
  obtain ⟨x, b, s, j⟩ := r
  obtain ⟨y, rfl⟩ := (bitsEquiv 9).surjective x
  simp only [← Matrix.mulVec_mulVec, sourceAxisSite_mulVec, sourceCanonicalChart, sourceChart_mulVec]
  have hMask : coordinateMask i = axisMask i := rfl
  have hW : w = X ∨ w = Y ∨ w = Z ∨ w = F ∨ w = G := by
    have h : ∀ a : Axis, a = X ∨ a = Y ∨ a = Z ∨ a = F ∨ a = G := by decide
    exact h w
  have hBasic (u : Axis) (hu : u ≠ F ∧ u ≠ G) :
      canonicalAxisParity (A := A) u (coordinateMask i) = minusSectorAction (pauliAxisWord u (coordinateMask i)) :=
    canonicalAxisParity_pauli u (coordinateMask i) hu
  rcases hW with rfl | rfl | rfl | rfl | rfl
  · rw [hBasic X (by decide), show pauliAxisWord X (coordinateMask i) = xWord (coordinateMask i) from rfl,
      if_neg (by decide : X ≠ Z), hMask, hr]
    exact @signFlaggedExtract_X_site 9 (MinusBasis 9 A) _ _ ρ hAdj hCenter i s y b j ψ
  · rw [hBasic Y (by decide), show pauliAxisWord Y (coordinateMask i) = yWord (coordinateMask i) from rfl,
      if_neg (by decide : Y ≠ Z), yWord_normal, coordinateMask_weight, hMask, hr]
    exact @signFlaggedExtract_Y_site 9 (MinusBasis 9 A) _ _ ρ hAdj hCenter i s y b j ψ
  · rw [hBasic Z (by decide), show pauliAxisWord Z (coordinateMask i) = zWord (coordinateMask i) from rfl,
      if_pos rfl, hMask, hr]
    exact @signFlaggedExtract_Z_site 9 (MinusBasis 9 A) _ _ ρ hAdj hCenter i s y b j ψ
  · rw [canonicalAxisParity_F, if_neg (by decide : F ≠ Z), hMask]
    exact signFlaggedExtract_F_site ρ hAdj hCenter i s y b j ψ
  · rw [canonicalAxisParity_G, if_neg (by decide : G ≠ Z), hMask]
    exact signFlaggedExtract_G_site ρ hAdj hCenter i s y b j ψ

end QSampVerif.HNTest
