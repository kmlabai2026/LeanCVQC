import Theorems.Lem_QSampVerif_ProtocolGraphOriginalFourPadInput
import Theorems.Lem_QSampVerif_ProtocolGraphOriginalCCZPadInput

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10300

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity Distillation TrapCode
open FourOriginalClearFrontier
open scoped Classical Matrix

noncomputable section

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Letter := ZMod 2 × ZMod 2
private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- The original graph input to Four has the exact original Four pad
and the separately fixed unopened CCZ complement. The physical
rectangular operator retains all of its ciphertext coordinates. -/
theorem originalGraphFour_padFiberInput
    (css : ∀ i : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v i))) (s : FourJobs jobs → ℂ)
    (p : Rows v d jobs → Letter)
    (columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → Word (jobs[j].resourceRows v) → ℂ)
    {S O : Type*} [Fintype S] [DecidableEq S] (η : S → ℂ) (aux : Matrix S S ℂ)
    (G : Matrix O ((Rows v d jobs → Bool) × S) ℂ) :
    let width := originalRosterWidth jobs v
    let pattern (i : FourJobs jobs) := jobs[originalRosterJobIndex jobs i].distillationOrientation v
    let E := originalRosterSelectedGraphSplit v d jobs S
    let book := originalRosterSelectedGraphPadSplit v d jobs p
    ∀ (F : FourOriginalRosterClear d width pattern css s 0),
    (∀ i l, (F i).columns l = columns (originalRosterJobIndex jobs i) (fourLeafIndex d i l.val)) →
    book.1 = R.originalRosterLeafPads →
    G *ᵥ (mbqcOriginalTerminalBankPauli p aux *ᵥ originalRosterGraphColumnVector columns η) =
      G.submatrix id E.symm *ᵥ F.padded (fun i l => book.1 i l.val)
        (mbqcOriginalTerminalBankPauli book.2 aux *ᵥ originalRosterCCZGraphComplement columns η) := by
  intro width pattern E book F hColumns hKeys
  have hInput : G *ᵥ (mbqcOriginalTerminalBankPauli p aux *ᵥ originalRosterGraphColumnVector columns η) =
      G.submatrix id E.symm *ᵥ F.padded (fun i l => R.originalRosterLeafPads i l.val)
        (originalRosterCCZGraphComplement (originalRosterGraphPaddedColumns p columns) (aux *ᵥ η)) :=
    R.originalRosterSelectedGraphPadInput css s p columns η aux G F hColumns hKeys
  have hAux : mbqcOriginalTerminalBankPauli book.2 aux *ᵥ originalRosterCCZGraphComplement columns η =
      originalRosterCCZGraphComplement (originalRosterGraphPaddedColumns p columns) (aux *ᵥ η) :=
    originalRosterCCZGraphComplement_selectedPads p aux columns η
  rw [hKeys,hAux]
  exact hInput

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
