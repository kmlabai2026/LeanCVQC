import Theorems.Lem_QSampVerif_ProtocolGraphOriginalFourPadSplit

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity Distillation TrapCode
open FourOriginalClearFrontier
open scoped Classical Matrix

noncomputable section

private abbrev Leaves (d : ℕ) (jobs : List PreparationTreeKind) := PreparationRosterLeaf d jobs
private abbrev Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : Leaves d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev Letter := ZMod 2 × ZMod 2

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- Put the actual parsed leaf pads back on their original selected
row addresses before splitting the preparation jobs. -/
def originalRosterSelectedGraphPadTable : Rows v d jobs → Letter := fun ⟨a,r⟩ =>
  let q := R.originalLeafPads a.1 a.2.val
  (q.1 r,q.2 r)

/-- The verifier's entire selected leaf pad table agrees with the
original recorded terminal rows. -/
theorem originalRosterSelectedGraphPadTable_recorded
    (pads : (Σ j : Fin (preparationRosterPlans v d bits π jobs tapes).length,
      Fin (preparationRosterPlans v d bits π jobs tapes)[j].shape.rows) → Letter)
    (hKeys : ∀ j : Fin (preparationRosterPlans v d bits π jobs tapes).length,
      ∀ r : Fin (preparationRosterPlans v d bits π jobs tapes)[j].shape.rows,
      let slot := mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v d bits π jobs tapes)) j.val r.val
      keys.getD slot [] = [decide ((pads ⟨j,r⟩).1 = 1),decide ((pads ⟨j,r⟩).2 = 1)]) :
    R.originalRosterSelectedGraphPadTable = pads ∘ R.originalRosterTerminalByLeaf := by
  funext ⟨⟨j,l⟩,r⟩
  exact R.originalRosterTerminalEmbedding_pad pads hKeys j l r

/-- Every original recorded terminal row packages into the same Four
word that the actual later verifier reads. -/
theorem originalRosterSelectedGraphPadSplit_recorded :
    (originalRosterSelectedGraphPadSplit v d jobs R.originalRosterSelectedGraphPadTable).1 = R.originalRosterLeafPads := by
  funext j l
  let L := (originalRosterSelectedGraphPadSplit v d jobs R.originalRosterSelectedGraphPadTable).1 j l
  let Q := R.originalRosterLeafPads j l
  have hPair (r : Fin (originalRosterWidth jobs v j)) : (L.1 r,L.2 r) = (Q.1 r,Q.2 r) :=
    originalRosterSelectedGraphPadSplit_four R.originalRosterSelectedGraphPadTable j l r
  exact Prod.ext (funext fun r => congrArg Prod.fst (hPair r)) (funext fun r => congrArg Prod.snd (hPair r))

/-- The unopened original CCZ leaf words stay fixed on a fiber of the
CCZ part of the exact selected graph pad table. -/
theorem originalRosterSelectedGraphPadSplit_ccz_eq {other : List Str}
    (Q : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes other)
    (hCCZ : (originalRosterSelectedGraphPadSplit v d jobs R.originalRosterSelectedGraphPadTable).2 =
      (originalRosterSelectedGraphPadSplit v d jobs Q.originalRosterSelectedGraphPadTable).2)
    (j : Fin jobs.length) (hj : jobs[j] = .ccz) (l : Fin (jobs[j].realCopies d)) :
    R.originalLeafPads j l.val = Q.originalLeafPads j l.val := by
  have hPair (r : Fin (jobs[j].resourceRows v)) :
      ((R.originalLeafPads j l.val).1 r,(R.originalLeafPads j l.val).2 r) =
      ((Q.originalLeafPads j l.val).1 r,(Q.originalLeafPads j l.val).2 r) :=
    congrFun hCCZ ⟨⟨⟨j,l⟩,r⟩,not_not_intro hj⟩
  exact Prod.ext (funext fun r => congrArg Prod.fst (hPair r)) (funext fun r => congrArg Prod.snd (hPair r))


end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
