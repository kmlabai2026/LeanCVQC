import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourcePrefix
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterPlainProduct
import Theorems.Lem_QSampVerif_NativeMBQCOriginalUniformChart
import Theorems.Lem_QSampVerif_NativeMBQCPauliHistory

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 11800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity Distillation NativeFixedTranscript
open scoped Matrix Classical

noncomputable section

private abbrev Live (plans : List MBQCCopyPlan) := ∀ i, MBQCOriginalRosterCopyWords plans 0 i

/-- The original graph basis separates the maximally mixed supplied
computation register into the graph vertices and the actual unused
source coordinates, with the entire tag and prover reference intact. -/
theorem mbqcOriginalSourcePrefixBasis_reference
    (plans : List MBQCCopyPlan) {r : ℕ} [NeZero r]
    (hSize : mbqcPlanVertices plans ≤ r*r) {S : Type*} (Ω : Matrix S S ℂ) :
    let F := mbqcOriginalSourcePrefixBasis plans hSize S
    (liveReference (RSPTagVertex r → Bool) Ω).submatrix F F =
      liveReference (Live plans) (liveReference (Qubits (r*r-mbqcPlanVertices plans)) Ω) := by
  intro F
  let m := mbqcPlanVertices plans
  let addr := nativeSourceGraphPrefixAddresses hSize
  let B := (Equiv.sumArrowEquivProdArrow (Fin m) (Fin (r*r-m)) Bool).symm.trans
    (Equiv.arrowCongr addr (Equiv.refl Bool))
  let C : Live plans ≃ Qubits m :=
    (Equiv.prodUnique (Live plans) Unit).symm.trans
      ((mbqcOriginalRosterInputEquiv plans Unit).trans (Equiv.prodUnique (Qubits m) Unit))
  let E := (C.prodCongr (Equiv.refl (Qubits (r*r-m)))).trans B
  have hF : F = (Equiv.prodAssoc _ _ _).symm.trans (E.prodCongr (Equiv.refl S)) := by
    ext x : 1
    rfl
  let D := (E.symm.prodCongr (Equiv.refl S)).trans (Equiv.prodAssoc _ _ _)
  have hChart : F = D.symm := hF
  have h := mbqcLiveReference_regroup E.symm Ω
  change (liveReference (Live plans) (liveReference (Qubits (r*r-m)) Ω)).submatrix D D = _ at h
  have h' := congrArg (fun M => M.submatrix D.symm D.symm) h
  simpa only [hChart,Matrix.submatrix_submatrix,Equiv.self_comp_symm,Matrix.submatrix_id_id] using h'.symm

/-- Transport a rectangular source arm onto the original graph input
without changing its reference mass. All unused computation columns
remain available to the same original arm. -/
theorem mbqcOriginalSourcePrefixBasis_refMass
    (plans : List MBQCCopyPlan) {r : ℕ} [NeZero r]
    (hSize : mbqcPlanVertices plans ≤ r*r) {S A : Type*} [Fintype S] [Fintype A]
    (Ω : Matrix S S ℂ) (K : Matrix A ((RSPTagVertex r → Bool) × S) ℂ) :
    let F := mbqcOriginalSourcePrefixBasis plans hSize S
    refMass (liveReference (Live plans) (liveReference (Qubits (r*r-mbqcPlanVertices plans)) Ω))
      (K.submatrix id F) = refMass (liveReference (RSPTagVertex r → Bool) Ω) K := by
  intro F
  rw [← mbqcOriginalSourcePrefixBasis_reference plans hSize Ω,refMass_reindex_columns]
  exact congrArg (refMass · K) (by
    ext x y
    simp only [F,Matrix.submatrix_apply,Equiv.apply_symm_apply])

end

end QSampVerif.HNTest.NativeLabel
