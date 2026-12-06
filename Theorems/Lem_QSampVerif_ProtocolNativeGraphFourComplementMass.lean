import Theorems.Lem_QSampVerif_ProtocolGraphOriginalFourReference
import Theorems.Lem_QSampVerif_ProtocolGraphOriginalCCZPadInput

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 11000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity Distillation TrapCode
open FourOriginalClearFrontier
open scoped Classical Matrix Kronecker

noncomputable section

private abbrev Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev CCZRows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  {a : Rows v d jobs // ¬ jobs[a.1.1] ≠ .ccz}
private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Letter := ZMod 2 × ZMod 2

private theorem graphTensor_mulVec {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix A A ℂ) (N : Matrix B B ℂ) (f : A → ℂ) (g : B → ℂ) (a : A) (b : B) :
    ((M ⊗ₖ N) *ᵥ (fun z : A × B => f z.1 * g z.2)) (a,b) = (M *ᵥ f) a * (N *ᵥ g) b := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The exact CCZ complement of one graph term, averaged over its
original unopened pad table, has the mixed reference on those same
wires. The original auxiliary matrix acts only on the same spectator
ket carried from the graph. -/
theorem originalRosterGraphCCZReference_average
    {v d : ℕ} {jobs : List PreparationTreeKind} {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O]
    (columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → Word (jobs[j].resourceRows v) → ℂ)
    (aux : Matrix S S ℂ) (η : S → ℂ) (G : Matrix O ((Rows v d jobs → Bool) × S) ℂ) :
    let B := CCZRows v d jobs → Bool
    let Pads := CCZRows v d jobs → Letter
    let Q := FourOriginalRosterWords d (originalRosterWidth jobs v) 0
    let E := originalRosterSelectedGraphSplit v d jobs S
    let u (z : B) := originalRosterCCZGraphComplement columns (fun _ : Unit => 1) (z,())
    (Fintype.card Pads : ℝ)⁻¹ * (∑ p : Pads,
      refMass (liveReference Q (amplitudeDensity
        (mbqcOriginalTerminalBankPauli p aux *ᵥ originalRosterCCZGraphComplement columns η)))
        (G.submatrix id E.symm)) =
      bornWeight u * refMass (liveReference (Rows v d jobs → Bool) (amplitudeDensity (aux *ᵥ η))) G := by
  intro B Pads Q E u
  have hFactor (p : Pads) :
      mbqcOriginalTerminalBankPauli p aux *ᵥ originalRosterCCZGraphComplement columns η =
        (mbqcTerminalRowPad p ⊗ₖ (1 : Matrix S S ℂ)) *ᵥ (fun z : B × S => u z.1 * (aux *ᵥ η) z.2) := by
    have hProduct (z : B × S) : originalRosterCCZGraphComplement columns η z = u z.1 * η z.2 := by
      simp only [u,originalRosterCCZGraphComplement,mul_one]
    rw [funext hProduct]
    funext ⟨a,b⟩
    change ((mbqcTerminalRowPad p ⊗ₖ aux) *ᵥ (fun z : B × S => u z.1 * η z.2)) (a,b) = _
    rw [graphTensor_mulVec,graphTensor_mulVec,Matrix.one_mulVec]
  simp only [hFactor]
  exact originalRosterSelectedGraphSplit_refMass_cczAverage (v := v) (d := d) (jobs := jobs) u (aux *ᵥ η) G

/-- The original nonnegative Four path budget remains bounded by the
same graph reference after averaging the unopened CCZ table. -/
theorem originalRosterGraphCCZReference_average_le
    {v d : ℕ} {jobs : List PreparationTreeKind} {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O]
    (columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → Word (jobs[j].resourceRows v) → ℂ)
    (aux : Matrix S S ℂ) (η : S → ℂ) (G : Matrix O ((Rows v d jobs → Bool) × S) ℂ)
    (weight : ℝ) (mass : (CCZRows v d jobs → Letter) → ℝ) :
    let B := CCZRows v d jobs → Bool
    let Pads := CCZRows v d jobs → Letter
    let Q := FourOriginalRosterWords d (originalRosterWidth jobs v) 0
    let E := originalRosterSelectedGraphSplit v d jobs S
    let u (z : B) := originalRosterCCZGraphComplement columns (fun _ : Unit => 1) (z,())
    (∀ p : Pads, mass p ≤ weight *
      refMass (liveReference Q (amplitudeDensity
        (mbqcOriginalTerminalBankPauli p aux *ᵥ originalRosterCCZGraphComplement columns η)))
        (G.submatrix id E.symm)) →
    (Fintype.card Pads : ℝ)⁻¹ * (∑ p : Pads, mass p) ≤
      weight * bornWeight u * refMass (liveReference (Rows v d jobs → Bool) (amplitudeDensity (aux *ᵥ η))) G := by
  intro B Pads Q E u hBound
  let M (p : Pads) := refMass (liveReference Q (amplitudeDensity
    (mbqcOriginalTerminalBankPauli p aux *ᵥ originalRosterCCZGraphComplement columns η))) (G.submatrix id E.symm)
  have hMean : (Fintype.card Pads : ℝ)⁻¹ * ∑ p, M p =
      bornWeight u * refMass (liveReference (Rows v d jobs → Bool) (amplitudeDensity (aux *ᵥ η))) G :=
    originalRosterGraphCCZReference_average columns aux η G
  calc
    _ ≤ (Fintype.card Pads : ℝ)⁻¹ * ∑ p : Pads, weight * M p :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hBound p) (by positivity)
    _ = weight * ((Fintype.card Pads : ℝ)⁻¹ * ∑ p : Pads, M p) := by rw [← Finset.mul_sum]; ring
    _ = _ := by rw [hMean,mul_assoc]

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
