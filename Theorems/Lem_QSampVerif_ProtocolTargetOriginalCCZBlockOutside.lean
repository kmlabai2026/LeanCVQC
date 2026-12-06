import Theorems.Lem_QSampVerif_ProtocolTargetOriginalFourCCZInput

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10500
set_option cleanup.letToHave false

namespace QSampVerif.TargetAcceptedLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode TriorthogonalCCZ
open HNTest.NativeMeasurement
open scoped Classical BigOperators

noncomputable section

private abbrev Cols (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies depth) →
    (Fin (jobs[j].resourceRows v) → ZMod 2) → ℂ

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
  (B : TargetAcceptedLayout v depth ambient lam C)

/-- The fixed H and zero roots, all other original CCZ blocks and the
original blank complement are kept as one external input. Each factor
uses its original physical placement. -/
def originalAfterFour_blockOutside
    (gates reports : ℕ)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (columns : Cols v depth (protocolPreparationJobs lam C)) (i : TargetCCZIndex lam C) :
    QState ambient :=
  let R := B.fourReplay gates reports hSlots
  let dec := FourRosterReplay.decorateRoster (R.originalRosterAfterFourColumns columns)
  let fixed := forestSelectedProduct B.place (fun a => a ∈ Set.range (targetOriginalFourRoots v depth lam C)) dec
  let block := targetOriginalCCZBlockColumn B.place dec
  fun x => fixed x * ((∏ j ∈ Finset.univ.erase i, block j x) * R.originalRosterAfterFourCCZBlank x)

/-- The rest of the original post-Four input lies entirely outside
the selected physical Section 10 interval. -/
theorem originalAfterFour_blockOutside_away
    (gates reports : ℕ)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (columns : Cols v depth (protocolPreparationJobs lam C)) (i : TargetCCZIndex lam C) :
    SupportedAwayFrom (targetOriginalCCZBlockWires B.place i) (B.originalAfterFour_blockOutside gates reports hSlots columns i) := by
  let R := B.fourReplay gates reports hSlots
  let dec := FourRosterReplay.decorateRoster (R.originalRosterAfterFourColumns columns)
  let select (a : PreparationRosterLeaf depth (protocolPreparationJobs lam C)) :=
    a ∈ Set.range (targetOriginalFourRoots v depth lam C)
  let selected (j : TargetCCZIndex lam C) (a : PreparationRosterLeaf depth (protocolPreparationJobs lam C)) :=
    FourRosterReplay.isPreparedLeaf a ∧ targetCCZRosterInterval j a.1.val
  let fixed := forestSelectedProduct B.place select dec
  let W := targetOriginalCCZBlockWires B.place
  let block := targetOriginalCCZBlockColumn B.place dec
  obtain ⟨hFixed,hDis⟩ := targetOriginalForest_block_disjoint B.place
  have hBlank : SupportedAwayFrom (W i) R.originalRosterAfterFourCCZBlank := by
    apply SupportedAwayFrom.of_subset (R.originalRosterAfterFourCCZBlank_away)
    rintro w ⟨a,ha,hw⟩
    exact ⟨a,ha.1,hw⟩
  have hBase : SupportedAwayFrom (W i) fixed :=
    (forestSelectedProduct_within B.place select dec).away_of_disjoint (hFixed i)
  have hRest : SupportedAwayFrom (W i) (fun x => ∏ j ∈ Finset.univ.erase i, block j x) := by
    intro x y h
    apply Finset.prod_congr rfl
    intro j hj
    have hBlock : SupportedWithin (W j) (block j) :=
      forestSelectedProduct_within B.place (selected j) dec
    exact (hBlock.away_of_disjoint (hDis j i (Finset.mem_erase.mp hj).1)) x y h
  exact hBase.mul (hRest.mul hBlank)

/-- A single actual original CCZ node sequence can start on the whole
joint post-Four register. The other roots, still unopened target
supplies and older physical complement stay with the common ambient
operator during its execution. -/
theorem originalAfterFour_blockFrontier_joint {before after : List PreparationTreeKind}
    (hJobs : protocolPreparationJobs lam C = cczGlobalJobs depth before after)
    (gates reports : ℕ)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (i : TargetCCZIndex lam C)
    (hStart : before.length = targetInstructionRosterBase lam C i.val.val)
    (hEnd : before.length+(gatePreparationJobs (cczDistillationNodes depth) true).length =
      targetInstructionRosterBase lam C (i.val.val+1))
    (columns : Cols v depth (protocolPreparationJobs lam C))
    (A : TargetCCZAuxiliaryBank v before.length depth (B.originalCCZBlock hJobs).roster)
    (member : CCZPublicMembers depth) (parent : CCZTreeNode depth → RegisterBasis v 3 → ℂ) :
    let R := B.fourReplay gates reports hSlots
    let P := B.originalCCZBlock hJobs
    let cs := originalCCZBlockColumns hJobs (R.originalRosterAfterFourColumns columns)
    let aux := P.originalCCZIntervalTargetAux gates reports B.keyDigits hSlots
    let outside := B.originalAfterFour_blockOutside gates reports hSlots columns i
    let external : QState ambient := fun x => aux x * outside x
    P.TreeExternal member external ∧
    R.originalRosterAfterFourCCZDecoratedCipher columns =
      P.originalArbitraryFrontier member gates reports B.keyDigits hSlots
        (Sum.elim (CCZGlobalPreparationLayout.originalCCZLeafPacketColumn cs) parent)
        [] (cczTreeNodeOrder depth) (fun _ => 1) external := by
  intro R P cs aux outside external
  let dec := FourRosterReplay.decorateRoster (R.originalRosterAfterFourColumns columns)
  let fixed := forestSelectedProduct B.place (fun a => a ∈ Set.range (targetOriginalFourRoots v depth lam C)) dec
  let block := targetOriginalCCZBlockColumn B.place dec
  have hTree := B.originalAfterFour_blockFrontier hJobs gates reports hSlots i hStart hEnd columns member parent
  dsimp only at hTree
  have hApart := (B.originalAfterFour_blockOutside_away gates reports hSlots columns i).of_subset
    (B.originalCCZBlock_place_in_interval hJobs i hStart hEnd)
  have hExt : P.TreeExternal member external := by
    intro node x y h
    have h1 := hTree.2 A node x y h
    have h2 := hApart x y (fun w hw => h w (fun hNode => by
      obtain ⟨a,p,_,rfl⟩ := hNode
      exact hw ⟨(a,p),rfl⟩))
    exact congrArg₂ (· * ·) h1 h2
  refine ⟨hExt,?_⟩
  funext x
  have hFull : R.originalRosterAfterFourCCZDecoratedCipher columns x = block i x * outside x := by
    have hPart := B.originalAfterFour_preparedBlocks gates reports hSlots columns x
    change R.originalRosterAfterFourCCZDecoratedCipher columns x =
      (fixed x * ∏ j, block j x) * R.originalRosterAfterFourCCZBlank x at hPart
    have hSplit : (∏ j, block j x) = block i x * ∏ j ∈ Finset.univ.erase i, block j x :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    rw [hPart,hSplit]
    change _ = block i x * (fixed x * ((∏ j ∈ Finset.univ.erase i, block j x) * R.originalRosterAfterFourCCZBlank x))
    ac_rfl
  let input := Sum.elim (CCZGlobalPreparationLayout.originalCCZLeafPacketColumn cs) parent
  let front (η : QState ambient) :=
    P.originalArbitraryFrontier member gates reports B.keyDigits hSlots input [] (cczTreeNodeOrder depth) (fun _ => 1) η
  have hRow : block i x = front aux x := hTree.1 x
  have hExtMul : front aux x * outside x = front external x := by
    let live : ℂ := ∏ j ∈ cczLiveSources ([] : List (CCZTreeNode depth)), P.originalArbitrarySourceColumn member input j x
    let fresh : ℂ := ((cczTreeNodeOrder depth).map
      (fun n => ∏ j : CCZPreparedAuxJob, P.auxRootColumn gates reports B.keyDigits hSlots n j x)).prod
    change live * (fresh * (1 * aux x)) * outside x = live * (fresh * (1 * (aux x * outside x)))
    simp only [one_mul,mul_assoc]
  exact hFull.trans ((congrArg (fun z : ℂ => z * outside x) hRow).trans hExtMul)

end
end QSampVerif.TargetAcceptedLayout
