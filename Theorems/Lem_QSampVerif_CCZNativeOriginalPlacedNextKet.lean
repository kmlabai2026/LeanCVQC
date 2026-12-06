import Theorems.Lem_QSampVerif_CCZNativeOriginalPlacedContinuation

set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Use (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Tail (v : ℕ) :=
  ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) × (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Reports (v : ℕ) := Use v × Tail v × Inactive v × SyndromeRetiredBank v
private abbrev Placed (v roles ambient : ℕ) := Fin roles × Fin (3*7^v) ↪ Fin ambient

/-- Inserting the actual retired report in the carried exterior preserves the restored physical row.
The same exterior column can therefore be used for the ket and its normalized reference budget. -/
theorem originalNodeRetiredParentAmbient_nextKet {n roles later : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (all : Placed v roles ambient) (next : Placed v later ambient)
    (hSubset : Set.range next ⊆ Set.range all)
    (hRetired : ∀ z ∈ node.retiredNodePackets member, ∀ u, P.place (z,u) ∉ Set.range next)
    (raw : Reports v) (ξ : AmbientPacketReference all → ℂ)
    (χ : QState ambient) (a : Alt v)
    (Q : Matrix (Qubits n) (RegisterBasis v 3 × P.OriginalNodePassiveSpectators node member) ℂ) :
    let A := ambientPacketBasis all
    let B := ambientPacketBasis next
    let M := P.originalNodeRetiredParentAmbient node member split tr raw Q
    let D := P.originalNodeRetiredParentInactiveDiagonal node member split tr raw (normalizedBasisForFrontier a)
    let ξ' := P.originalCCZPlacedNextOutsideColumn node member split tr all next raw ξ
    (M * D) *ᵥ (fun x => χ x * ξ (A x).2) = (M * D) *ᵥ (fun x => χ x * ξ' (B x).2) := by
  intro A B M D ξ'
  let E := P.originalNodeRetiredParentPlacement node member split tr
  let fill (x : Qubits ambient) := B.symm (0,(B x).2)
  have hExterior (x : Qubits ambient) : (A (fill x)).2 = (A x).2 :=
    oldOutside_unchanged all next hSubset x
  have hReport (x : Qubits ambient) : (E (fill x)).2 = (E x).2 := by
    apply P.originalNodeRetiredParentPlacement_reports_congr node member split tr
    intro z u hz
    exact originalPlacedBankOutside_fill next x (P.place (z,u)) (hRetired z hz u)
  have hColumn (x : Qubits ambient) :
      ξ' (B x).2 = if (E x).2 = raw then ξ (A x).2 else 0 := by
    change (if (E (fill x)).2 = raw then ξ (A (fill x)).2 else 0) = _
    rw [hReport,hExterior]
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  apply congrArg (M *ᵥ ·)
  ext x
  simp only [D,originalNodeRetiredParentInactiveDiagonal,Matrix.mulVec_diagonal,hColumn]
  change (if (E x).2 = raw then _ else 0) * _ = (if (E x).2 = raw then _ else 0) * _
  by_cases h : (E x).2 = raw
  · simp only [h,if_true]
  · simp only [h,if_false,zero_mul]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
