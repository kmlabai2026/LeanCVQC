import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourRankedGeometry
import Theorems.Lem_QSampVerif_ProtocolOriginalFourCCZPreparedForest

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 11200
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript
open TriorthogonalCCZ TrapCode Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev Cuts (jobs : List PreparationTreeKind) (d : ℕ) := (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev OuterBasis (v d : ℕ) (jobs : List PreparationTreeKind) (S : Type*) :=
  FourOriginalRosterWords d (originalRosterWidth jobs v) (Cuts jobs d) × ((OriginalRosterCCZRows v d jobs → Bool) × S)

/-- The decoration replies retain an outer operator shared by all private
refinements of a fixed visible Four graph record. Their total reference
mass is exactly the reference mass at that Four record. -/
theorem originalGraphFour_decoratedOuter_common
    {v d bits bits' base ambient source₁ source₂ gates reports : ℕ}
    {π π' : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes tapes' keys keys' : List Str}
    (L : FourRosterReplay v d bits base ambient source₁ gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits' base ambient source₂ gates reports π' jobs tapes' keys')
    (hPlace : L.originalWirePlacement = R.originalWirePlacement)
    {S : Type*} [Fintype S] [DecidableEq S]
    (P : Prover) (cap start count : ℕ)
    (η : S → ℂ) (G : Matrix (Qubits P.n) (OuterBasis v d jobs S) ℂ) :
    let A := OriginalRosterAfterFourCCZWords v d jobs
    let Ω := L.originalRosterAfterFourCCZPlacement * nativePacketUniformReference A * L.originalRosterAfterFourCCZPlacementᴴ
    let outer₀ := L.originalRosterAfterFourCCZOuter η G
    let outer₁ := R.originalRosterAfterFourCCZOuter η G
    let left (a : Path P start count) :=
      (adaptivePathKraus P (L.originalRosterPublicDecorationNext cap) start count a [] * outer₀).submatrix
        id L.originalRosterAfterFourCCZDecoration
    let right (a : Path P start count) :=
      (adaptivePathKraus P (R.originalRosterPublicDecorationNext cap) start count a [] * outer₁).submatrix
        id R.originalRosterAfterFourCCZDecoration
    (∀ a, left a = right a) ∧ (∑ a : Path P start count, refMass Ω (left a)) = refMass Ω outer₀ := by
  intro A Ω outer₀ outer₁ left right
  have hOuter : outer₀ = outer₁ := L.originalRosterAfterFourCCZOuter_eq_of_wirePlacement R hPlace η G
  have hNext := L.originalRosterPublicDecorationNext_eq_of_wirePlacement R hPlace cap
  have hDec := L.originalRosterAfterFourCCZDecoration_eq_of_wirePlacement R hPlace
  let K (a : Path P start count) := adaptivePathKraus P (L.originalRosterPublicDecorationNext cap) start count a []
  refine ⟨?_,?_⟩
  · intro a
    unfold left right
    rw [hOuter,hNext,hDec]
  · have hMass (a : Path P start count) : refMass Ω (left a) = refMass Ω (K a * outer₀) :=
      L.originalRosterAfterFourCCZDecoration_refMass (K a * outer₀)
    rw [Finset.sum_congr rfl (fun a _ => hMass a)]
    exact refMass_complete_outer Ω outer₀ K (adaptivePathKraus_gram P (L.originalRosterPublicDecorationNext cap) start count [])

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
