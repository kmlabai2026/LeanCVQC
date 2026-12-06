import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourInputWeight
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentTerminalWeight

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 11500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open scoped Classical Matrix

noncomputable section

private abbrev Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev CCZRows (v d : ℕ) (jobs : List PreparationTreeKind) := {a : Rows v d jobs // ¬ jobs[a.1.1] ≠ .ccz}
private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Columns (v d : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → (Fin (jobs[j].resourceRows v) → ZMod 2) → ℂ

attribute [local irreducible] originalRosterGraphColumnVector refMass liveReference

private theorem originalGraphPadWeight_product {I Ref O : Type*} [Fintype I] [Fintype Ref] [DecidableEq Ref] [Fintype O]
    (u : (I → Bool) → ℂ) (η : Ref → ℂ) (aux : Matrix Ref Ref ℂ) (G : Matrix O ((I → Bool) × Ref) ℂ) :
    let Pad := I → ZMod 2 × ZMod 2
    (Fintype.card Pad : ℝ)⁻¹ * ∑ p : Pad,
      bornWeight (G *ᵥ (mbqcOriginalTerminalBankPauli p aux *ᵥ fun z => u z.1 * η z.2)) =
      bornWeight u * refMass (liveReference (I → Bool) (amplitudeDensity (aux *ᵥ η))) G := by
  intro Pad
  have h := mbqcOriginalTerminalCoherentFrame_meanWeight (I := I) (fun _ => (0,0)) (fun _ => 0) aux G u η
  dsimp only at h
  simpa only [mbqcOriginalTerminalCoherentFrame_bornWeight] using h

/-- The actual selected graph product has exactly its clear weight
times the common ciphertext reference when its complete terminal pad
is averaged, preserving the carried graph spectator. -/
theorem originalRosterGraphProduct_padWeight {v d : ℕ} {jobs : List PreparationTreeKind} {Ref O : Type*}
    [Fintype Ref] [DecidableEq Ref] [Fintype O]
    (columns : Columns v d jobs) (η : Ref → ℂ) (aux : Matrix Ref Ref ℂ)
    (G : Matrix O ((Rows v d jobs → Bool) × Ref) ℂ) :
    let B := Rows v d jobs → Bool
    let Pad := Rows v d jobs → ZMod 2 × ZMod 2
    let u (z : B) := originalRosterGraphColumnVector columns (fun _ : Unit => 1) (z,())
    (Fintype.card Pad : ℝ)⁻¹ * ∑ p : Pad,
      bornWeight (G *ᵥ (mbqcOriginalTerminalBankPauli p aux *ᵥ originalRosterGraphColumnVector columns η))
      = bornWeight u * refMass (liveReference B (amplitudeDensity (aux *ᵥ η))) G := by
  intro B Pad u
  let ψ (z : B × Ref) := u z.1 * η z.2
  have hψ : originalRosterGraphColumnVector columns η = ψ := by
    funext z
    simp only [ψ,u,originalRosterGraphColumnVector,mbqcOriginalTerminalLeafProduct,mul_one]
  rw [hψ]
  let encoded (decideRow : DecidableEq (Rows v d jobs)) : Prop :=
    letI : DecidableEq (Rows v d jobs) := decideRow
    (Fintype.card Pad : ℝ)⁻¹ * ∑ p : Pad,
      bornWeight (G *ᵥ (mbqcOriginalTerminalBankPauli p aux *ᵥ ψ)) =
      bornWeight u * refMass (liveReference B (amplitudeDensity (aux *ᵥ η))) G
  have hClassic : encoded (Classical.decEq _) := originalGraphPadWeight_product u η aux G
  have hDecide : Classical.decEq (Rows v d jobs) = (inferInstance : DecidableEq (Rows v d jobs)) := Subsingleton.elim _ _
  exact (congrArg encoded hDecide).mp hClassic

private theorem transferGraphReferenceBound (entered fourMass graphMass ref previous : ℝ)
    (hBudget : entered ≤ fourMass * ref) (hNorm : fourMass = graphMass) (hGraph : previous = graphMass * ref) :
    entered ≤ previous := by
  rwa [hNorm,← hGraph] at hBudget

/-- The literal Four reference budget averaged over the unopened CCZ
word is the same entering graph product mass. Both sides retain the
original rectangular operator and the same outside spectator. -/
theorem originalRosterGraphFour_enteringReference_le {v d : ℕ} {jobs : List PreparationTreeKind} {Ref O : Type*}
    [Fintype Ref] [DecidableEq Ref] [Fintype O]
    (V : ∀ i : FourJobs jobs, AddSubgroup (Fin (originalRosterWidth jobs v i) → ZMod 2)) (s : FourJobs jobs → ℂ)
    (columns : Columns v d jobs) (η : Ref → ℂ) (aux : Matrix Ref Ref ℂ)
    (G : Matrix O ((Rows v d jobs → Bool) × Ref) ℂ) :
    let pattern (j : FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    let Pad := Rows v d jobs → ZMod 2 × ZMod 2
    let CCZ := CCZRows v d jobs → ZMod 2 × ZMod 2
    let Q := FourOriginalRosterWords d (originalRosterWidth jobs v) 0
    let E := originalRosterSelectedGraphSplit v d jobs Ref
    ∀ (F : FourOriginalRosterClear d (originalRosterWidth jobs v) pattern V s 0) (mass : CCZ → ℝ),
    (∀ i l, (F i).columns l = columns (originalRosterJobIndex jobs i) (fourLeafIndex d i l.val)) →
    (∀ p : CCZ, mass p ≤ F.weight * refMass (liveReference Q (amplitudeDensity
      (mbqcOriginalTerminalBankPauli p aux *ᵥ originalRosterCCZGraphComplement columns η))) (G.submatrix id E.symm)) →
    (Fintype.card CCZ : ℝ)⁻¹ * (∑ p : CCZ, mass p) ≤ (Fintype.card Pad : ℝ)⁻¹ * ∑ p : Pad,
      bornWeight (G *ᵥ (mbqcOriginalTerminalBankPauli p aux *ᵥ originalRosterGraphColumnVector columns η)) := by
  intro pattern Pad CCZ Q E F mass hColumns hMass
  have hRef := originalRosterGraphCCZReference_average_le (v := v) (d := d) (jobs := jobs) columns aux η G F.weight mass hMass
  have hNorm := originalRosterGraphFour_inputWeight (v := v) (d := d) (jobs := jobs) V s columns F hColumns
  have hPad := originalRosterGraphProduct_padWeight (v := v) (d := d) (jobs := jobs) columns η aux G
  let ref := refMass (liveReference (Rows v d jobs → Bool) (amplitudeDensity (aux *ᵥ η))) G
  let unopened := bornWeight (fun z : CCZRows v d jobs → Bool => originalRosterCCZGraphComplement columns (fun _ : Unit => 1) (z,()))
  let graph := bornWeight (fun z : Rows v d jobs → Bool => originalRosterGraphColumnVector columns (fun _ : Unit => 1) (z,()))
  let entered := (Fintype.card CCZ : ℝ)⁻¹ * ∑ p : CCZ, mass p
  let previous := (Fintype.card Pad : ℝ)⁻¹ * ∑ p : Pad,
    bornWeight (G *ᵥ (mbqcOriginalTerminalBankPauli p aux *ᵥ originalRosterGraphColumnVector columns η))
  exact transferGraphReferenceBound entered (F.weight * unopened) graph ref previous hRef hNorm hPad


end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
