import Theorems.Lem_QSampVerif_CCZNativeGlobalPlacement

set_option autoImplicit false
set_option maxRecDepth 4500

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode

/-- A fixed coordinate witness for proofs of a local use-bank operator.
Only the injective placement is used by that operator. -/
noncomputable def nativeUseCoordinateLayout (v : ℕ) :
    Σ ambient, CCZGlobalPreparationLayout v 1 ambient [] [] := by
  let jobs := cczGlobalJobs 1 [] []
  let tapes : List Str := List.replicate jobs.length []
  let π : Equiv.Perm (Fin (3*7^v)) := Equiv.refl _
  let plans := preparationRosterPlans v 1 0 π jobs tapes
  let copies := mbqcVerifierCopies 0 0 0 plans
  let keys : List Str := List.replicate (copies.map MBQCVerifierCopy.terminalRounds).sum []
  exact ⟨mbqcPlanVertices plans, {
    bits := 0
    base := 0
    sourceRounds := 0
    π := π
    tapes := tapes
    keys := keys
    tapes_length := by change jobs.length = tapes.length; simp [tapes]
    dataFits := by change 0 + mbqcPlanVertices plans ≤ mbqcPlanVertices plans; simp
    keysFit := by change (copies.map MBQCVerifierCopy.terminalRounds).sum ≤ keys.length; simp [keys] }⟩

/-- The single internal node of the depth-one coordinate witness. -/
def nativeUseCoordinateNode : CCZTreeNode 1 :=
  ⟨0, (0 : Fin 1)⟩

end QSampVerif.TriorthogonalCCZ
