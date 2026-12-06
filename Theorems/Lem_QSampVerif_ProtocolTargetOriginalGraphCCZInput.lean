import Theorems.Lem_QSampVerif_ProtocolGraphOriginalPadColumns
import Theorems.Lem_QSampVerif_ProtocolGraphOriginalFourPadProjection
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalFourCCZInput

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 12000

namespace QSampVerif.TargetAcceptedLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode TriorthogonalCCZ PauliBinary
open HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Columns (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies depth) →
    (Fin (jobs[j].resourceRows v) → ZMod 2) → ℂ
private abbrev Rows (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf depth jobs, Fin (jobs[a.1].resourceRows v)

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
  (B : TargetAcceptedLayout v depth ambient lam C)

/-- The exact unopened half of the actual selected graph pad table
supplies each original CCZ leaf under its incoming packet key.
This holds across every Four leaf pad in the same CCZ pad fiber. -/
theorem originalAfterFour_graphBlockLeafPads {before after : List PreparationTreeKind}
    (hJobs : Jobs lam C = cczGlobalJobs depth before after)
    (gates reports : ℕ)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (p : Rows v depth (Jobs lam C) → ZMod 2 × ZMod 2) (clear : Columns v depth (Jobs lam C)) :
    let F := B.fourReplay gates reports hSlots
    let P := B.originalCCZBlock hJobs
    let split := FourRosterReplay.originalRosterSelectedGraphPadSplit v depth (Jobs lam C)
    let padded := FourRosterReplay.originalRosterGraphPaddedColumns p clear
    let cc := originalCCZBlockColumns hJobs (F.originalRosterAfterFourColumns padded)
    let cf := originalCCZBlockColumns hJobs clear
    let π := PreparationTreeKind.reportPerm v P.π
    (split p).2 = (split F.originalRosterSelectedGraphPadTable).2 →
    ∀ (leaf : Fin (14^depth)) (a : RegisterBasis v 3),
      CCZGlobalPreparationLayout.originalCCZLeafPacketColumn cc leaf a =
        CCZGlobalPreparationLayout.originalPaddedChildColumn π
          (fun r => P.originalPacketPad (.inl (leaf,r)) B.keyDigits) (P.originalCCZLeafClearColumn cf leaf) a := by
  intro F P split padded cc cf π hSame
  apply B.originalAfterFour_blockLeafPads hJobs gates reports hSlots padded clear
  intro j l hCCZ
  let q := F.originalLeafPads j l.val
  have hRow (r : Fin ((Jobs lam C)[j].resourceRows v)) : p ⟨⟨j,l⟩,r⟩ = (q.1 r,q.2 r) :=
    congrFun hSame ⟨⟨⟨j,l⟩,r⟩,not_not_intro hCCZ⟩
  have hWord : (fun r => (p ⟨⟨j,l⟩,r⟩).1, fun r => (p ⟨⟨j,l⟩,r⟩).2) = q :=
    Prod.ext (funext fun r => congrArg Prod.fst (hRow r)) (funext fun r => congrArg Prod.snd (hRow r))
  change (wordPadMatrix (fun r => (p ⟨⟨j,l⟩,r⟩).1, fun r => (p ⟨⟨j,l⟩,r⟩).2) *ᵥ clear j l) =
    wordPadMatrix q *ᵥ clear j l
  rw [hWord]

end

end QSampVerif.TargetAcceptedLayout
