import Theorems.Lem_QSampVerif_ProtocolPreparedRosterSelection
import Theorems.Lem_QSampVerif_CCZNativeTreeRootDensity

set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 4800000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open Distillation TrapCode PauliBinary CCZInjection
open HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

def fourRosterReplay (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports) :
    FourRosterReplay v depth P.bits P.base ambient P.sourceRounds gates reports P.π (cczGlobalJobs depth before after) P.tapes P.keys :=
  ⟨P.tapes_length,P.dataFits,P.keysFit,hDigits,hSlots⟩

/-- Every actively used packet lies in the retained original Four/CCZ
preparation forest: CCZ sources keep their selected copy and auxiliary
jobs use their surviving first Four leaf. -/
theorem place_mem_preparedForest (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (p : CCZTreePacket depth) (j : Fin (3*7^v)) :
    P.place (p,j) ∈ forestSelectedWires (P.fourRosterReplay gates reports hDigits hSlots).originalWirePlacement
      FourRosterReplay.isPreparedLeaf := by
  let a := cczTreePreparedAddress v depth before after (p,j)
  refine ⟨a,?_,rfl⟩
  rcases p with ⟨leaf,r⟩ | ⟨node,q⟩
  · exact Or.inl (cczGlobalLeafJob_kind depth before after)
  · exact Or.inr rfl

/-- The unselected original preparation residual is genuinely external
to the complete native Section 10 tree, even for branch-selected members. -/
theorem preparedForest_external (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (member : CCZPublicMembers depth) (ref : QState ambient)
    (hRef : SupportedAwayFrom (forestSelectedWires (P.fourRosterReplay gates reports hDigits hSlots).originalWirePlacement
      FourRosterReplay.isPreparedLeaf) ref) : P.TreeExternal member ref := by
  intro node x y h
  apply hRef
  intro j hj
  apply h
  rintro ⟨p,q,_,rfl⟩
  exact hj (P.place_mem_preparedForest gates reports hDigits hSlots p q)

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
