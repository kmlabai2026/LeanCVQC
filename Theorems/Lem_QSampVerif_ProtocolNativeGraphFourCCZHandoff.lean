import Theorems.Lem_QSampVerif_ProtocolOriginalFourCCZAmbientInput
import Theorems.Lem_QSampVerif_ProtocolGraphOriginalCCZPadInput

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 11200

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode
open FourOriginalClearFrontier
open scoped Classical Matrix

noncomputable section

private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Cuts (jobs : List PreparationTreeKind) (d : ℕ) :=
  (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev Columns (v d : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → Word (jobs[j].resourceRows v) → ℂ

variable {v d bits base ambient sourceRounds gates reports : ℕ}
  {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
  (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- At a passing original Four cell, its retained padded root and
the exact unopened graph CCZ pad fiber give the actual ambient input
of the original decoration. The spectator continues through the same
rectangular ciphertext operator. -/
theorem originalGraphFour_paddedCCZInput
    (css : ∀ i : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v i))) (s : FourJobs jobs → ℂ)
    (root : ∀ i : FourJobs jobs, Key (originalRosterWidth jobs v i))
    (hRoot : R.originalRosterKeyTape.1 = root)
    (p : Rows v d jobs → ZMod 2 × ZMod 2) (columns : Columns v d jobs)
    {S O : Type*} [Fintype S] [DecidableEq S] (η : S → ℂ) (aux : Matrix S S ℂ)
    (G : Matrix O (FourOriginalRosterWords d (originalRosterWidth jobs v) (Cuts jobs d) ×
      ((OriginalRosterCCZRows v d jobs → Bool) × S)) ℂ) :
    let width := originalRosterWidth jobs v
    let pattern (j : FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    let c := (originalRosterSelectedGraphPadSplit v d jobs p).2
    let η' := aux *ᵥ η
    let padded := originalRosterGraphPaddedColumns p columns
    (∀ i : FourJobs jobs, let j := originalRosterJobIndex jobs i
      mixedSingleWalsh (publicFrameSplit (pattern i))
        (jobs[j].plainResourceColumn v (R.originalJobSecret j) π) = cssAmplitudes (css i) (s i)) →
    G *ᵥ (fourOriginalRosterIdealRoots d width pattern css s).padded (fun j _ => root j)
      (mbqcOriginalTerminalBankPauli c aux *ᵥ originalRosterCCZGraphComplement columns η) =
      R.originalRosterAfterFourCCZOuter η' G *ᵥ R.originalRosterAfterFourCCZCipher padded := by
  intro width pattern c η' padded hFrame
  have hPad : mbqcOriginalTerminalBankPauli c aux *ᵥ originalRosterCCZGraphComplement columns η =
      originalRosterCCZGraphComplement padded η' := originalRosterCCZGraphComplement_selectedPads p aux columns η
  rw [hPad,← hRoot]
  exact R.originalRosterAfterFourCCZOuter_mulVec css s hFrame padded η' G

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
