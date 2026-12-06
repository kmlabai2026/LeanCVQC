import Theorems.Lem_QSampVerif_ProtocolOriginalFourCCZPreparedForest
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalArbitraryCCZInput

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 12500

namespace QSampVerif.TargetAcceptedLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode TriorthogonalCCZ
open HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

private abbrev Columns (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies depth) →
    (Fin (jobs[j].resourceRows v) → ZMod 2) → ℂ

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
  (B : TargetAcceptedLayout v depth ambient lam C)

/-- The actual post-decoration program receives the surviving zero
and H roots, each chronological original CCZ block, and the unchanged
outside basis ket. All columns use the same accepted physical roster. -/
theorem originalAfterFour_preparedBlocks
    (gates reports : ℕ)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (columns : Columns v depth (protocolPreparationJobs lam C)) (x : Qubits ambient) :
    let R := B.fourReplay gates reports hSlots
    let dec := FourRosterReplay.decorateRoster (R.originalRosterAfterFourColumns columns)
    R.originalRosterAfterFourCCZDecoratedCipher columns x =
      ((forestSelectedProduct B.place (fun a => a ∈ Set.range (targetOriginalFourRoots v depth lam C)) dec x) *
        ∏ i : TargetCCZIndex lam C, targetOriginalCCZBlockColumn B.place dec i x) *
        R.originalRosterAfterFourCCZBlank x := by
  intro R dec
  have hForest := R.originalRosterAfterFourCCZDecoratedCipher_forest columns x
  have hPart := targetOriginalForest_partition B.place dec x
  change R.originalRosterAfterFourCCZDecoratedCipher columns x =
    forestSelectedProduct B.place FourRosterReplay.isPreparedLeaf dec x *
      R.originalRosterAfterFourCCZBlank x at hForest
  exact hForest.trans (congrArg (fun z => z * R.originalRosterAfterFourCCZBlank x) hPart)

/-- In any actual CCZ interval, the post-Four block contains the
arbitrary unopened graph leaves with the same original normalized
node supplies and target auxiliaries as the accepted verifier. -/
theorem originalAfterFour_blockInput {before after : List PreparationTreeKind}
    (hJobs : protocolPreparationJobs lam C = cczGlobalJobs depth before after)
    (gates reports : ℕ)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (i : TargetCCZIndex lam C)
    (hStart : before.length = targetInstructionRosterBase lam C i.val.val)
    (hEnd : before.length+(gatePreparationJobs (cczDistillationNodes depth) true).length =
      targetInstructionRosterBase lam C (i.val.val+1))
    (columns : Columns v depth (protocolPreparationJobs lam C)) (x : Qubits ambient) :
    let R := B.fourReplay gates reports hSlots
    let prepared := R.originalRosterAfterFourColumns columns
    let P := B.originalCCZBlock hJobs
    let cs := originalCCZBlockColumns hJobs prepared
    targetOriginalCCZBlockColumn B.place (FourRosterReplay.decorateRoster prepared) i x =
      (∏ leaf : Fin (14^depth), CCZGlobalPreparationLayout.originalCCZLeafPacketColumn cs leaf
        (fun r => P.decoderPacketReport x (.inl (leaf,r)))) *
      (∏ node : CCZTreeNode depth, ∏ job : CCZPreparedAuxJob, P.auxRootColumn gates reports B.keyDigits hSlots node job x) *
      P.originalCCZIntervalTargetAux gates reports B.keyDigits hSlots x := by
  intro R prepared P cs
  exact B.originalCCZBlock_arbitraryInput hJobs gates reports hSlots i hStart hEnd prepared
    (R.originalRosterAfterFourColumns_root columns) x

end

end QSampVerif.TargetAcceptedLayout
