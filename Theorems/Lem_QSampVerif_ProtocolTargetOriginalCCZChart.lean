import Theorems.Lem_QSampVerif_ProtocolTargetCCZOriginalLayout
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestFold
import Theorems.Lem_QSampVerif_CCZNativeTreeForestScope
import Theorems.Lem_QSampVerif_CCZNativeTreeTargetSupport

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

namespace QSampVerif.TargetAcceptedLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation
open TriorthogonalCCZ HNTest.NativeMeasurement
open scoped Classical

noncomputable section

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
variable (B : TargetAcceptedLayout v depth ambient lam C)

/-- Reinterpreting the accepted roster as a particular CCZ root chart
preserves every selected prepared column, its decoration, and its wires. -/
theorem originalCCZBlock_selectedProduct {before after : List PreparationTreeKind}
    (hJobs : protocolPreparationJobs lam C = cczGlobalJobs depth before after)
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (select : ℕ → Prop) (x : Qubits ambient) :
    let P := B.originalCCZBlock hJobs
    let F := P.fourRosterReplay gates reports B.keyDigits hSlots
    forestSelectedProduct B.place (fun a => FourRosterReplay.isPreparedLeaf a ∧ select a.1.val)
        (B.fourReplay gates reports hSlots).preparedLeaf x =
      forestSelectedProduct F.originalWirePlacement (fun a => FourRosterReplay.isPreparedLeaf a ∧ select a.1.val)
        F.preparedLeaf x := by
  intro P F
  have transfer (jobs : List PreparationTreeKind) (h : protocolPreparationJobs lam C = jobs) :
      let F' : FourRosterReplay v depth B.bits B.base ambient B.sourceRounds gates reports B.perm jobs B.tapes B.keys :=
        ⟨by rw [← h]; exact B.tapesLength, by rw [← h]; exact B.dataFits,
          by rw [← h]; exact B.keysFit,B.keyDigits,hSlots⟩
      forestSelectedProduct B.place (fun a => FourRosterReplay.isPreparedLeaf a ∧ select a.1.val)
          (B.fourReplay gates reports hSlots).preparedLeaf x =
        forestSelectedProduct F'.originalWirePlacement (fun a => FourRosterReplay.isPreparedLeaf a ∧ select a.1.val)
          F'.preparedLeaf x := by
    subst jobs
    rfl
  exact transfer _ hJobs

private theorem castPreparedAddress {jobs actual : List PreparationTreeKind} (h : jobs = actual)
    (a : PreparedRosterAddress v depth jobs) :
    let b : PreparedRosterAddress v depth actual := h ▸ a
    b.1.val = a.1.val ∧
      (FourRosterReplay.isPreparedLeaf ⟨b.1,b.2.1⟩ ↔ FourRosterReplay.isPreparedLeaf ⟨a.1,a.2.1⟩) := by
  subst actual
  exact ⟨rfl,Iff.rfl⟩

/-- Each literal Section 10 packet, including every auxiliary receiver,
belongs to the selected original prepared interval for that CCZ root. -/
theorem originalCCZBlock_place_in_interval {before after : List PreparationTreeKind}
    (hJobs : protocolPreparationJobs lam C = cczGlobalJobs depth before after)
    (i : TargetCCZIndex lam C)
    (hStart : before.length = targetInstructionRosterBase lam C i.val.val)
    (hEnd : before.length+(gatePreparationJobs (cczDistillationNodes depth) true).length =
      targetInstructionRosterBase lam C (i.val.val+1)) :
    Set.range (B.originalCCZBlock hJobs).place ⊆ targetOriginalCCZBlockWires B.place i := by
  rintro _ ⟨⟨p,q⟩,rfl⟩
  let a := cczTreePreparedAddress v depth before after (p,q)
  let b : PreparedRosterAddress v depth (protocolPreparationJobs lam C) := hJobs.symm ▸ a
  have hCast := castPreparedAddress hJobs.symm a
  have hRange := CCZGlobalPreparationLayout.treePreparedAddress_between (before := before) (after := after) p q
  have hLeaf : FourRosterReplay.isPreparedLeaf ⟨a.1,a.2.1⟩ := by
    rcases p with ⟨l,r⟩ | ⟨n,r⟩
    · exact Or.inl (cczGlobalLeafJob_kind depth before after)
    · exact Or.inr rfl
  have hi : targetCCZRosterInterval i b.1.val := by
    change targetInstructionRosterBase lam C i.val.val ≤ b.1.val ∧
      b.1.val < targetInstructionRosterBase lam C (i.val.val+1)
    rw [hCast.1,← hStart,← hEnd]
    exact hRange
  exact ⟨b,⟨hCast.2.mpr hLeaf,hi⟩,(B.originalCCZBlock_place hJobs (p,q)).symm⟩

end

end QSampVerif.TargetAcceptedLayout
