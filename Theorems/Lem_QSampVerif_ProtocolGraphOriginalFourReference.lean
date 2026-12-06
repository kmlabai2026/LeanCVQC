import Theorems.Lem_QSampVerif_ProtocolGraphOriginalFourComplements
import Theorems.Lem_QSampVerif_NativeMBQCOriginalUniformChart
import Theorems.Lem_QSampVerif_NativeMBQCOriginalTerminalWeight

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity Distillation NativeFixedTranscript CCZInjection
open FourOriginalClearFrontier
open scoped Classical Matrix Kronecker

noncomputable section

private abbrev Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev CCZRows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  {a : Rows v d jobs // ¬jobs[a.1.1] ≠ .ccz}

variable {v d : ℕ} {jobs : List PreparationTreeKind}

/-- The exact selected graph reference mass is the same after splitting
into the Four chart, unopened CCZ words and original spectator. -/
theorem originalRosterSelectedGraphSplit_refMass {S O : Type*} [Fintype S] [Fintype O]
    (Ω : Matrix S S ℂ) (G : Matrix O ((Rows v d jobs → Bool) × S) ℂ) :
    let Q := FourOriginalRosterWords d (originalRosterWidth jobs v) 0
    let B := CCZRows v d jobs → Bool
    let E := originalRosterSelectedGraphSplit v d jobs S
    refMass (liveReference Q (liveReference B Ω)) (G.submatrix id E.symm) =
      refMass (liveReference (Rows v d jobs → Bool) Ω) G := by
  intro Q B E
  let e : (Rows v d jobs → Bool) ≃ Q × B :=
    let split := Equiv.piEquivPiSubtypeProd (fun a : Rows v d jobs => jobs[a.1.1] ≠ .ccz) (fun _ => Bool)
    let words := (Equiv.arrowCongr (originalRosterFourGraphRows v d jobs).symm (Equiv.refl Bool)).trans (fourRosterLeafWords jobs v d)
    split.trans (words.prodCongr (Equiv.refl _))
  rw [refMass_reindex_columns,Equiv.symm_symm]
  exact congrArg (fun X => refMass X G) (mbqcLiveReference_regroup e Ω)

private theorem graphTerminalSpectator_reference_average {I Q S O : Type*}
    [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S] [Fintype O]
    (u : (I → Bool) → ℂ) (η : S → ℂ) (K : Matrix O (Q × ((I → Bool) × S)) ℂ) :
    let ψ (z : (I → Bool) × S) := u z.1 * η z.2
    let P (p : I → ZMod 2 × ZMod 2) := mbqcTerminalRowPad p ⊗ₖ (1 : Matrix S S ℂ)
    (Fintype.card (I → ZMod 2 × ZMod 2) : ℝ)⁻¹ * (∑ p : I → ZMod 2 × ZMod 2,
      refMass (liveReference Q (amplitudeDensity (P p *ᵥ ψ))) K) =
        bornWeight u * refMass (liveReference Q (liveReference (I → Bool) (amplitudeDensity η))) K := by
  intro ψ P
  let mixed := ((Fintype.card Q : ℂ)⁻¹) • (1 : Matrix Q Q ℂ)
  let Φ : Matrix ((I → Bool) × S) ((I → Bool) × S) ℂ →ₗ[ℂ]
      Matrix (Q × ((I → Bool) × S)) (Q × ((I → Bool) × S)) ℂ :=
    Matrix.kroneckerBilinear (R := ℂ) (α := ℂ) mixed
  let twirl (eq : DecidableEq I) : Prop :=
    letI : DecidableEq I := eq
    (Fintype.card (I → ZMod 2 × ZMod 2) : ℂ)⁻¹ •
      (∑ p : I → ZMod 2 × ZMod 2,
        P p * amplitudeDensity ψ * (P p)ᴴ) =
        (bornWeight u : ℂ) • nativeMeasuredUniformReference (amplitudeDensity η)
  have hClassical : twirl (Classical.decEq I) := mbqcTerminalRowPad_product_twirl u η
  have hChoice : Classical.decEq I = (inferInstance : DecidableEq I) := Subsingleton.elim _ _
  have hTwirl : (Fintype.card (I → ZMod 2 × ZMod 2) : ℂ)⁻¹ •
      (∑ p : I → ZMod 2 × ZMod 2, P p * amplitudeDensity ψ * (P p)ᴴ) =
        (bornWeight u : ℂ) • nativeMeasuredUniformReference (amplitudeDensity η) :=
    (congrArg twirl hChoice).mp hClassical
  have h := congrArg Φ hTwirl
  simp only [map_smul,map_sum] at h
  have hRef : nativeMeasuredUniformReference (A := I → Bool) (amplitudeDensity η) =
      liveReference (I → Bool) (amplitudeDensity η) := by
    ext ⟨x,s⟩ ⟨y,t⟩
    by_cases he : x = y <;> simp only [nativeMeasuredUniformReference,liveReference,
      Matrix.kronecker_apply,Matrix.smul_apply,Matrix.one_apply,he,if_true,if_false]
  have hK := congrArg (fun X => refMass X K) h
  have hCast : (Fintype.card (I → ZMod 2 × ZMod 2) : ℂ)⁻¹ =
      (((Fintype.card (I → ZMod 2 × ZMod 2) : ℝ)⁻¹ : ℝ) : ℂ) := by
    simp only [Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [hCast,refMass_realScale,refMass_sum,refMass_realScale,hRef] at hK
  have hDyad (p : I → ZMod 2 × ZMod 2) : P p * amplitudeDensity ψ * (P p)ᴴ = amplitudeDensity (P p *ᵥ ψ) :=
    physicalConjugation_dyad (P p) ψ ψ
  simp only [hDyad] at hK
  exact hK

/-- Averaging the retained original CCZ pads produces exactly the
selected graph reference mass, while the Four live register stays
maximally mixed and the same arbitrary spectator remains in place. -/
theorem originalRosterSelectedGraphSplit_refMass_cczAverage {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O]
    (u : (CCZRows v d jobs → Bool) → ℂ) (η : S → ℂ) (G : Matrix O ((Rows v d jobs → Bool) × S) ℂ) :
    let Q := FourOriginalRosterWords d (originalRosterWidth jobs v) 0
    let B := CCZRows v d jobs → Bool
    let Pads := CCZRows v d jobs → ZMod 2 × ZMod 2
    let E := originalRosterSelectedGraphSplit v d jobs S
    let ψ (z : B × S) := u z.1 * η z.2
    let keep (p : Pads) := (mbqcTerminalRowPad p ⊗ₖ (1 : Matrix S S ℂ)) *ᵥ ψ
    (Fintype.card Pads : ℝ)⁻¹ * (∑ p : Pads,
      refMass (liveReference Q (amplitudeDensity (keep p))) (G.submatrix id E.symm)) =
        bornWeight u * refMass (liveReference (Rows v d jobs → Bool) (amplitudeDensity η)) G := by
  intro Q B Pads E ψ keep
  have hMass := graphTerminalSpectator_reference_average (I := CCZRows v d jobs) (Q := Q) (S := S) (O := O)
    u η (G.submatrix id E.symm)
  have hReindex := originalRosterSelectedGraphSplit_refMass (v := v) (d := d) (jobs := jobs) (S := S) (O := O)
    (amplitudeDensity η) G
  exact hMass.trans (congrArg (fun m => bornWeight u * m) hReindex)

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
