import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestSlots
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalBoundaryPadSlots

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 7600

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open TrapCode CCZInjection Distillation
open scoped Classical

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
variable (R : NativeCCZRun v depth ambient)
variable (B : TargetAcceptedLayout v depth ambient lam C)
variable (hJobs : R.jobs = protocolPreparationJobs lam C)

private abbrev Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev Members := R.Roots → CCZPublicMembers depth

private theorem sourcePacket_eq_of_pastMembers (past : ℕ) (left right : R.Members)
    (h : ∀ j n, (R.literalForestNodeEquiv (j,n)).val < past → left j n = right j n)
    (j : R.Roots) (a : MagicSource depth) (ha : a ∈ cczLiveSources (R.originalCCZTreePrefix past j))
    (r : Fin 3) : a.packet (left j) r = a.packet (right j) r := by
  cases a with
  | inl a => rfl
  | inr n =>
    have hp : n ∈ R.originalCCZTreePrefix past j := (mem_cczLiveSources.mp ha).1
    have hs := h j n ((R.mem_originalCCZTreePrefix past j n).mp hp)
    change n.retainedPacket (left j) r = n.retainedPacket (right j) r
    simp only [CCZTreeNode.retainedPacket,hs]

/-- Future public choices leave the already occupied original packet slots unchanged. -/
theorem originalCCZForestSlots_eq_of_pastMembers (past : ℕ) (left right : R.Members)
    (h : ∀ j n, (R.literalForestNodeEquiv (j,n)).val < past → left j n = right j n) :
    R.originalCCZForestSlots lam C past left = R.originalCCZForestSlots lam C past right := by
  have hPackets (j : R.Roots) (p : CCZTreePacket depth) :
      (∃ a ∈ cczLiveSources (R.originalCCZTreePrefix past j), ∃ r, a.packet (left j) r = p) ↔
      (∃ a ∈ cczLiveSources (R.originalCCZTreePrefix past j), ∃ r, a.packet (right j) r = p) := by
    constructor
    · rintro ⟨a,ha,r,hr⟩
      exact ⟨a,ha,r,(R.sourcePacket_eq_of_pastMembers past left right h j a ha r).symm.trans hr⟩
    · rintro ⟨a,ha,r,hr⟩
      exact ⟨a,ha,r,(R.sourcePacket_eq_of_pastMembers past left right h j a ha r).trans hr⟩
  ext p
  rcases p with ⟨j,a⟩|a
  · change ((∃ p ∈ cczLiveSources (R.originalCCZTreePrefix past j), ∃ r, p.packet (left j) r = a) ∨ _) ↔
      ((∃ p ∈ cczLiveSources (R.originalCCZTreePrefix past j), ∃ r, p.packet (right j) r = a) ∨ _)
    exact or_congr (hPackets j a) Iff.rfl
  · rfl

/-- Choosing the current or a later public member preserves the actual admitted
controller, provided the already disclosed selections are held fixed. -/
theorem originalCCZForestFrontier_of_pastMembers (past : ℕ) (left right : R.Members)
    (h : ∀ j n, (R.literalForestNodeEquiv (j,n)).val < past → left j n = right j n)
    (keys : R.Roots → MagicSource depth → RegisterKeys v 3) (s : NativeCCZKeyState v)
    (old : R.OriginalCCZForestFrontier B hJobs left keys past s) :
    R.OriginalCCZForestFrontier B hJobs right keys past s := by
  refine ⟨old.valid,fun j n hn => (old.usedMembers j n hn).trans (h j n hn),old.unusedControl,old.freshPads,?_⟩
  intro j a ha r
  rw [← R.sourcePacket_eq_of_pastMembers past left right h j a ha r]
  exact old.livePads j a ha r

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
