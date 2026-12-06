import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestFamilyGeometry
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalNodeOrder

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical

private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) :=
  Fin (cczRootJobIndices R.jobs).length
private abbrev Rounds := cczDistillationNodeRounds

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {past : ℕ}
variable (R T : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
variable (hR : R.jobs = protocolPreparationJobs lam C) (hT : T.jobs = protocolPreparationJobs lam C)

private theorem sameOriginalBlock {before after before' after' : List PreparationTreeKind}
    (left : protocolPreparationJobs lam C = cczGlobalJobs depth before after)
    (right : protocolPreparationJobs lam C = cczGlobalJobs depth before' after')
    (hLength : before.length = before'.length)
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports) :
    let P := B.originalCCZBlock left
    let Q := B.originalCCZBlock right
    P.place = Q.place ∧
      (∀ a, P.originalPacketPad a B.keyDigits = Q.originalPacketPad a B.keyDigits) ∧
      (∀ n a, P.auxOriginalOrder gates reports B.keyDigits hSlots n a =
        Q.auxOriginalOrder gates reports B.keyDigits hSlots n a) := by
  obtain ⟨rfl,rfl⟩ := cczGlobalJobs_split_eq (left.symm.trans right) hLength
  exact ⟨rfl,fun _ => rfl,fun _ _ => rfl⟩

/-- Reading one original accepted layout with another common ledger
keeps exactly its own packet coordinates, recorded pads and orders. -/
theorem originalCCZReplayBlock_sameLayout
    (geom : R.SuffixGeometryOn T (past*Rounds))
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (j : Roots R) :
    let e := R.originalCCZRootIndexEquiv T (hR.trans hT.symm)
    let P := R.originalCCZReplayBlock B hR j
    let Q := T.originalCCZReplayBlock B hT (e j)
    P.place = Q.place ∧
      (∀ a, P.originalPacketPad a B.keyDigits = Q.originalPacketPad a B.keyDigits) ∧
      (∀ n a, P.auxOriginalOrder gates reports B.keyDigits hSlots n a =
        Q.auxOriginalOrder gates reports B.keyDigits hSlots n a) := by
  intro e P Q
  have hj : e j = geom.otherRoot j := Fin.ext rfl
  have hLength : (R.rootAt j).before.length = (T.rootAt (e j)).before.length := hj ▸ geom.otherRoot_beforeLength j
  exact sameOriginalBlock B (hR.symm.trans (R.rootAt j).jobsEq) (hT.symm.trans (T.rootAt (e j)).jobsEq)
    hLength gates reports hSlots

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
