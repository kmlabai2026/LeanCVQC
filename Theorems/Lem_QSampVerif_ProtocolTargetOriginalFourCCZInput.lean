import Theorems.Lem_QSampVerif_ProtocolOriginalFourCCZPreparedForest
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalArbitraryCCZInput
import Theorems.Lem_QSampVerif_CCZNativeOriginalArbitraryFrontier
import Theorems.Lem_QSampVerif_CCZNativeOriginalRootHandoff

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 12500

namespace QSampVerif.TargetAcceptedLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode TriorthogonalCCZ
open HNTest.NativeMeasurement PauliBinary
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

/-- The original post-Four block is precisely the initial arbitrary
CCZ frontier. Its unopened target auxiliaries can be carried as a
single external factor through every original node. -/
theorem originalAfterFour_blockFrontier {before after : List PreparationTreeKind}
    (hJobs : protocolPreparationJobs lam C = cczGlobalJobs depth before after)
    (gates reports : ℕ)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (i : TargetCCZIndex lam C)
    (hStart : before.length = targetInstructionRosterBase lam C i.val.val)
    (hEnd : before.length+(gatePreparationJobs (cczDistillationNodes depth) true).length =
      targetInstructionRosterBase lam C (i.val.val+1))
    (columns : Columns v depth (protocolPreparationJobs lam C)) (member : CCZPublicMembers depth)
    (parent : CCZTreeNode depth → RegisterBasis v 3 → ℂ) :
    let R := B.fourReplay gates reports hSlots
    let prepared := R.originalRosterAfterFourColumns columns
    let P := B.originalCCZBlock hJobs
    let cs := originalCCZBlockColumns hJobs prepared
    let aux := P.originalCCZIntervalTargetAux gates reports B.keyDigits hSlots
    (∀ x : Qubits ambient,
      targetOriginalCCZBlockColumn B.place (FourRosterReplay.decorateRoster prepared) i x =
        P.originalArbitraryFrontier member gates reports B.keyDigits hSlots
          (Sum.elim (CCZGlobalPreparationLayout.originalCCZLeafPacketColumn cs) parent)
          [] (cczTreeNodeOrder depth) (fun _ => 1) aux x) ∧
    ∀ _A : TargetCCZAuxiliaryBank v before.length depth P.roster, P.TreeExternal member aux := by
  intro R prepared P cs aux
  refine ⟨?_,?_⟩
  · intro x
    have hBlock := B.originalAfterFour_blockInput hJobs gates reports hSlots i hStart hEnd columns x
    exact hBlock.trans (P.originalArbitraryFrontier_initial member gates reports B.keyDigits hSlots cs parent aux x).symm
  · intro A node x y h
    have hAway : SupportedAwayFrom (Set.range P.place) aux :=
      P.originalRootUntouched_away gates reports B.keyDigits hSlots A
    exact hAway x y (fun w hw => h w (fun hNode => by
      obtain ⟨a,p,_,rfl⟩ := hNode
      exact hw ⟨(a,p),rfl⟩))

private theorem originalAfterFour_leafPadTransport
    (gates reports : ℕ)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (columns clear : Columns v depth (protocolPreparationJobs lam C))
    (jobs : List PreparationTreeKind) (h : protocolPreparationJobs lam C = jobs) :
    let F := B.fourReplay gates reports hSlots
    let F' : FourRosterReplay v depth B.bits B.base ambient B.sourceRounds gates reports B.perm jobs B.tapes B.keys :=
      ⟨by rw [← h]; exact B.tapesLength,by rw [← h]; exact B.dataFits,by rw [← h]; exact B.keysFit,B.keyDigits,hSlots⟩
    let cc : Columns v depth jobs := h ▸ F.originalRosterAfterFourColumns columns
    let cf : Columns v depth jobs := h ▸ clear
    (∀ (j : Fin (protocolPreparationJobs lam C).length) (l : Fin ((protocolPreparationJobs lam C)[j].realCopies depth)),
      (protocolPreparationJobs lam C)[j] = .ccz →
      columns j l = wordPadMatrix (F.originalLeafPads j l.val) *ᵥ clear j l) →
    ∀ (j : Fin jobs.length) (l : Fin (jobs[j].realCopies depth)), jobs[j] = .ccz →
      cc j l = wordPadMatrix (F'.originalLeafPads j l.val) *ᵥ cf j l := by
  subst jobs
  intro F F' cc cf hColumns j l hCCZ
  exact (F.originalRosterAfterFourColumns_ccz columns j l hCCZ).trans (hColumns j l hCCZ)

/-- The selected graph Pauli on every unopened leaf is exactly the
original packet-wise encryption at the incoming Section 10 cut. -/
theorem originalAfterFour_blockLeafPads {before after : List PreparationTreeKind}
    (hJobs : protocolPreparationJobs lam C = cczGlobalJobs depth before after)
    (gates reports : ℕ)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (columns clear : Columns v depth (protocolPreparationJobs lam C)) :
    let F := B.fourReplay gates reports hSlots
    let P := B.originalCCZBlock hJobs
    let cc := originalCCZBlockColumns hJobs (F.originalRosterAfterFourColumns columns)
    let cf := originalCCZBlockColumns hJobs clear
    let π := PreparationTreeKind.reportPerm v P.π
    (∀ (j : Fin (protocolPreparationJobs lam C).length) (l : Fin ((protocolPreparationJobs lam C)[j].realCopies depth)),
      (protocolPreparationJobs lam C)[j] = .ccz →
      columns j l = wordPadMatrix (F.originalLeafPads j l.val) *ᵥ clear j l) →
    ∀ (leaf : Fin (14^depth)) (a : RegisterBasis v 3),
      CCZGlobalPreparationLayout.originalCCZLeafPacketColumn cc leaf a =
        CCZGlobalPreparationLayout.originalPaddedChildColumn π
          (fun r => P.originalPacketPad (.inl (leaf,r)) B.keyDigits) (P.originalCCZLeafClearColumn cf leaf) a := by
  intro F P cc cf π hColumns leaf a
  let atLeaf := CCZGlobalPreparationLayout.originalCCZRosterLeaf (before := before) (after := after) leaf
  have hLocal := B.originalAfterFour_leafPadTransport gates reports hSlots columns clear _ hJobs hColumns
    atLeaf.1 atLeaf.2 (cczGlobalLeafJob_kind depth before after)
  exact P.originalCCZLeafPacketColumn_padded gates reports B.keyDigits hSlots cc cf leaf a hLocal

end

end QSampVerif.TargetAcceptedLayout
