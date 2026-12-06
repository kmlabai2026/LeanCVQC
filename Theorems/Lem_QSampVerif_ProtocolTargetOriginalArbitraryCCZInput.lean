import Theorems.Lem_QSampVerif_CCZNativeOriginalTreeSeed
import Theorems.Lem_QSampVerif_ProtocolFourOriginalKeptRoots
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalCCZChart
import Theorems.Lem_QSampVerif_ProtocolCCZRootBlockDisjoint

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 12500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode TriorthogonalCCZ HNTest.NativeMeasurement
open scoped Classical

noncomputable section

private abbrev Columns (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies depth) → (Fin (jobs[j].resourceRows v) → ZMod 2) → ℂ

namespace TriorthogonalCCZ.CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- The actual untouched target auxiliaries in this CCZ interval,
on the same roster as the active Section 10 node inputs. -/
def originalCCZIntervalTargetAux (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports) :
    QState ambient :=
  let F := P.fourRosterReplay gates reports hDigits hSlots
  forestSelectedProduct F.originalWirePlacement
    (fun a => FourRosterReplay.isPreparedLeaf a ∧ before.length < a.1.val ∧
      a.1.val < before.length+cczEvaluationJobs.length) F.preparedLeaf

/-- The post-Four original block supplies arbitrary Section 10 leaf
columns, the exact original normalized auxiliaries at every Section 10
node, and the unopened target auxiliary packets. -/
theorem selectedCCZInterval_arbitraryInput (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (columns : Columns v depth (cczGlobalJobs depth before after)) :
    let F := P.fourRosterReplay gates reports hDigits hSlots
    let jobs := cczGlobalJobs depth before after
    (∀ i : Fin (fourPreparationJobIndices jobs).length,
      columns (FourRosterReplay.originalRosterJobIndex jobs i) (FourRosterReplay.originalRosterRootLeaf depth i) =
        F.originalRosterPaddedRoot i) →
    ∀ x : Qubits ambient,
      forestSelectedProduct F.originalWirePlacement (fun a => FourRosterReplay.isPreparedLeaf a ∧
        before.length ≤ a.1.val ∧ a.1.val < before.length+(gatePreparationJobs (cczDistillationNodes depth) true).length)
        (FourRosterReplay.decorateRoster columns) x =
      (∏ leaf : Fin (14^depth), originalCCZLeafPacketColumn columns leaf
        (fun r => P.decoderPacketReport x (.inl (leaf,r)))) *
        (∏ node : CCZTreeNode depth, ∏ job : CCZPreparedAuxJob, P.auxRootColumn gates reports hDigits hSlots node job x) *
        P.originalCCZIntervalTargetAux gates reports hDigits hSlots x := by
  intro F jobs hRoots x
  let dec := FourRosterReplay.decorateRoster columns
  have hCCZ (leaf : Fin (14^depth)) :
      originalCCZLeafPacketColumn dec leaf = originalCCZLeafPacketColumn columns leaf := by
    let addr := originalCCZRosterLeaf (before := before) (after := after) leaf
    let h := cczGlobalLeafJob_kind depth before after
    have hKind : jobs[addr.1] ≠ .cnotPair := fun he => (by decide : PreparationTreeKind.ccz ≠ .cnotPair) (h.symm.trans he)
    let E := originalCCZLeafRegisterEquiv _ h v
    exact congrArg (fun f => f ∘ E.symm)
      (congrFun (FourRosterReplay.decorateRoster_other columns addr.1 hKind) addr.2)
  have hLeaf := P.selectedCCZLeafRoster_packetProduct gates reports hDigits hSlots dec x
  dsimp only at hLeaf
  simp only [hCCZ] at hLeaf
  have hAux : forestSelectedProduct F.originalWirePlacement isTreeAuxRoot dec x =
      ∏ node : CCZTreeNode depth, ∏ job : CCZPreparedAuxJob, P.auxRootColumn gates reports hDigits hSlots node job x := by
    rw [P.selectedAuxRoster_product_of_columns gates reports hDigits hSlots dec x]
    apply Finset.prod_congr rfl
    intro node _
    apply Finset.prod_congr rfl
    intro job _
    have hNo : job.kind ≠ .ccz := by
      rcases job with j | (j | (j | j)) <;> intro hz <;> cases hz
    let a := auxRoot (before := before) (after := after) node job
    have hFour : jobs[a.1] ≠ .ccz := fun h => hNo ((auxJob_kind node job).symm.trans h)
    have hCol : dec a.1 a.2 = F.preparedLeaf a.1 a.2 :=
      F.originalRosterDecorated_selectedFour columns hRoots a.1 a.2 hFour rfl
    unfold auxRootColumn forestColumn
    exact congrFun hCol _
  let keep (a : PreparationRosterLeaf depth jobs) := FourRosterReplay.isPreparedLeaf a ∧
    before.length < a.1.val ∧ a.1.val < before.length+cczEvaluationJobs.length
  have hKeep : forestSelectedProduct F.originalWirePlacement keep dec x =
      P.originalCCZIntervalTargetAux gates reports hDigits hSlots x := by
    unfold originalCCZIntervalTargetAux forestSelectedProduct
    apply Finset.prod_congr rfl
    intro a ha
    have hK := ((@Finset.mem_filter _ keep (fun b => Classical.propDecidable (keep b)) Finset.univ a).mp ha).2
    have hSize : cczEvaluationJobs.length ≤ (gatePreparationJobs (cczDistillationNodes depth) true).length := by
      simp [gatePreparationJobs]
    have hFour := cczGlobalJob_nonCCZ_of_inside depth before after a.1 hK.2.1
      (hK.2.2.trans_le (Nat.add_le_add_left hSize _))
    have hCol := F.originalRosterDecorated_selectedFour columns hRoots a.1 a.2 hFour (hK.1.resolve_left hFour)
    unfold forestColumn
    exact congrFun hCol _
  have hParts := P.selectedCCZInterval_partition gates reports hDigits hSlots dec x
  dsimp only at hParts
  rw [hParts,hLeaf,hAux,show forestSelectedProduct F.originalWirePlacement keep dec x = _ from hKeep]

end TriorthogonalCCZ.CCZGlobalPreparationLayout

namespace TargetAcceptedLayout

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
variable (B : TargetAcceptedLayout v depth ambient lam C)

/-- The original global post-Four columns in the selected root chart.
The cast follows the actual equality of the two job lists. -/
def originalCCZBlockColumns {before after : List PreparationTreeKind}
    (hJobs : protocolPreparationJobs lam C = cczGlobalJobs depth before after)
    (columns : Columns v depth (protocolPreparationJobs lam C)) :
    Columns v depth (cczGlobalJobs depth before after) :=
  hJobs ▸ columns

private theorem originalCCZBlock_decoratedTransport (gates reports : ℕ)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (columns : Columns v depth (protocolPreparationJobs lam C)) (select : ℕ → Prop)
    (jobs : List PreparationTreeKind) (h : protocolPreparationJobs lam C = jobs) (x : Qubits ambient) :
    let F := B.fourReplay gates reports hSlots
    let F' : FourRosterReplay v depth B.bits B.base ambient B.sourceRounds gates reports B.perm jobs B.tapes B.keys :=
      ⟨by rw [← h]; exact B.tapesLength,by rw [← h]; exact B.dataFits,by rw [← h]; exact B.keysFit,B.keyDigits,hSlots⟩
    let cs : Columns v depth jobs := h ▸ columns
    (∀ j : Fin (fourPreparationJobIndices (protocolPreparationJobs lam C)).length,
      columns (FourRosterReplay.originalRosterJobIndex (protocolPreparationJobs lam C) j)
        (FourRosterReplay.originalRosterRootLeaf depth j) = F.originalRosterPaddedRoot j) →
    (∀ j : Fin (fourPreparationJobIndices jobs).length,
      cs (FourRosterReplay.originalRosterJobIndex jobs j) (FourRosterReplay.originalRosterRootLeaf depth j) =
        F'.originalRosterPaddedRoot j) ∧
    forestSelectedProduct B.place (fun a => FourRosterReplay.isPreparedLeaf a ∧ select a.1.val)
        (FourRosterReplay.decorateRoster columns) x =
      forestSelectedProduct F'.originalWirePlacement (fun a => FourRosterReplay.isPreparedLeaf a ∧ select a.1.val)
        (FourRosterReplay.decorateRoster cs) x := by
  subst jobs
  exact fun hRoots => ⟨hRoots,rfl⟩

/-- Supply the arbitrary Section 10 leaf amplitude and each normalized
original node's auxiliaries from the accepted target's actual global
roster at this instruction's original interval. -/
theorem originalCCZBlock_arbitraryInput {before after : List PreparationTreeKind}
    (hJobs : protocolPreparationJobs lam C = cczGlobalJobs depth before after)
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (i : TargetCCZIndex lam C)
    (hStart : before.length = targetInstructionRosterBase lam C i.val.val)
    (hEnd : before.length+(gatePreparationJobs (cczDistillationNodes depth) true).length =
      targetInstructionRosterBase lam C (i.val.val+1))
    (columns : Columns v depth (protocolPreparationJobs lam C)) :
    let F := B.fourReplay gates reports hSlots
    let jobs := protocolPreparationJobs lam C
    let P := B.originalCCZBlock hJobs
    let cs := originalCCZBlockColumns hJobs columns
    (∀ j : Fin (fourPreparationJobIndices jobs).length,
      columns (FourRosterReplay.originalRosterJobIndex jobs j) (FourRosterReplay.originalRosterRootLeaf depth j) =
        F.originalRosterPaddedRoot j) →
    ∀ x : Qubits ambient,
      targetOriginalCCZBlockColumn B.place (FourRosterReplay.decorateRoster columns) i x =
        (∏ leaf : Fin (14^depth), CCZGlobalPreparationLayout.originalCCZLeafPacketColumn cs leaf
          (fun r => P.decoderPacketReport x (.inl (leaf,r)))) *
        (∏ node : CCZTreeNode depth, ∏ job : CCZPreparedAuxJob, P.auxRootColumn gates reports B.keyDigits hSlots node job x) *
        P.originalCCZIntervalTargetAux gates reports B.keyDigits hSlots x := by
  intro F jobs P cs hRoots x
  let select (j : ℕ) := before.length ≤ j ∧
    j < before.length+(gatePreparationJobs (cczDistillationNodes depth) true).length
  obtain ⟨hLocal,hTransport⟩ := B.originalCCZBlock_decoratedTransport gates reports hSlots columns select _ hJobs x hRoots
  refine Eq.trans ?_ (hTransport.trans (P.selectedCCZInterval_arbitraryInput gates reports B.keyDigits hSlots cs hLocal x))
  unfold targetOriginalCCZBlockColumn targetCCZRosterInterval select
  rw [← hStart,← hEnd]

end TargetAcceptedLayout

end

end QSampVerif
