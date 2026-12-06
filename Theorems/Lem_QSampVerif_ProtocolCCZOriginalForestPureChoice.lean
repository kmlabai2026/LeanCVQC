import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestRawAverage
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureKet
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestRecordedPad

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 10500
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Members {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Roots R → CCZPublicMembers depth

variable {v depth ambient lam past : ℕ} {C : TargetCircuit}
variable (R : NativeCCZRun v depth ambient) (member chosen : Members R)
variable (h : ∀ j n, (R.literalForestNodeEquiv (j,n)).val < past → member j n = chosen j n)

private theorem occupiedPad_member (p : R.originalCCZForestSlots lam C past member → Pad (Positions v)) :
    occupiedPadValue (memberPadEquiv (lam := lam) (C := C) R member chosen h p) = occupiedPadValue p := by
  ext a : 1
  let e := Equiv.setCongr (R.originalCCZForestSlots_eq_of_pastMembers (lam := lam) (C := C) past member chosen h)
  let q := memberPadEquiv (lam := lam) (C := C) R member chosen h p
  by_cases ha : a ∈ R.originalCCZForestSlots lam C past member
  · let a' := e ⟨a,ha⟩
    rw [show occupiedPadValue q a = q a' from occupiedPadValue_at q a',occupiedPadValue_at p ⟨a,ha⟩]
    exact congrArg p (e.symm_apply_apply ⟨a,ha⟩)
  · have hq : a ∉ R.originalCCZForestSlots lam C past chosen := by
      rw [← R.originalCCZForestSlots_eq_of_pastMembers past member chosen h]
      exact ha
    rw [occupiedPadValue,dif_neg hq,occupiedPadValue,dif_neg ha]

include h in
private theorem livePacket_eq (j : Roots R) (a : MagicSource depth)
    (ha : a ∈ cczLiveSources (R.originalCCZTreePrefix past j)) (r : Fin 3) :
    a.packet (member j) r = a.packet (chosen j) r := by
  rcases a with a|n
  · rfl
  · have hn := (R.mem_originalCCZTreePrefix past j n).1 (mem_cczLiveSources.mp ha).1
    change n.retainedPacket (member j) r = n.retainedPacket (chosen j) r
    simp only [CCZTreeNode.retainedPacket,h j n hn]

/-- The pure state entering an original CCZ node is unchanged when
its public member cells are filled after the previous boundary. -/
theorem pureKet_member (B : TargetAcceptedLayout v depth ambient lam C)
    (jobs : R.jobs = protocolPreparationJobs lam C)
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : Roots R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (p : R.originalCCZForestSlots lam C past member → Pad (Positions v))
    (order : TargetCCZIndex lam C → Fin 3 → Bool)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient)
    (retired : Roots R → QState ambient) (blank : QState ambient) :
    R.originalCCZForestPureKet B jobs past chosen gates reports hSlots clear
      (occupiedPadValue (memberPadEquiv (lam := lam) (C := C) R member chosen h p)) order fresh retired blank =
    R.originalCCZForestPureKet B jobs past member gates reports hSlots clear
      (occupiedPadValue p) order fresh retired blank := by
  rw [occupiedPad_member R member chosen h p]
  funext x
  unfold NativeCCZRun.originalCCZForestPureKet
  apply congrArg (· * _)
  apply Finset.prod_congr rfl
  intro j _
  apply congrArg (· * retired j x)
  unfold NativeCCZRun.originalCCZForestTreeKet originalArbitraryFrontier
  apply congrArg (· * _)
  apply Finset.prod_congr rfl
  intro a ha
  have hPacket (r : Fin 3) : a.packet (member j) r = a.packet (chosen j) r := livePacket_eq R member chosen h j a ha r
  simp only [originalArbitrarySourceColumn,NativeCCZRun.originalCCZForestPaddedColumns,hPacket]

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical

variable {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)

/-- The original retired report coordinates are determined by the past
public member choices, including those of the retained children. -/
theorem originalCCZForestResidue_of_pastMembers (past : ℕ)
    (left right : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers depth)
    (h : ∀ j n, (R.literalForestNodeEquiv (j,n)).val < past → left j n = right j n)
    (j : Fin (cczRootJobIndices R.jobs).length) (ρ : QState ambient)
    (hRet : (R.rootAt j).layout.TreeResidueSupported (left j) (R.originalCCZTreePrefix past j) ρ) :
    (R.rootAt j).layout.TreeResidueSupported (right j) (R.originalCCZTreePrefix past j) ρ := by
  intro x y hxy
  apply hRet x y
  intro n hn
  have hRank := (R.mem_originalCCZTreePrefix past j n).mp hn
  have hChild (i : Fin 14) (r : Fin 3) : n.childPacket (left j) i r = n.childPacket (right j) i r := by
    by_cases hi : n.1.val+1 < depth
    · rw [n.childPacket_node _ _ _ hi,n.childPacket_node _ _ _ hi]
      have hBefore : (R.literalForestNodeEquiv (j,n.childNode i hi)).val < (R.literalForestNodeEquiv (j,n)).val := by
        rw [R.literalForestNodeEquiv_val,R.literalForestNodeEquiv_val]
        exact Nat.add_lt_add_left (cczTreeChildOrdinal_lt n i hi) _
      simp only [CCZTreeNode.retainedPacket,h j (n.childNode i hi) (hBefore.trans hRank)]
    · have hl : n.1.val+1 = depth := by have := n.1.isLt; omega
      rw [n.childPacket_leaf _ _ _ hl,n.childPacket_leaf _ _ _ hl]
  have hChildRange : (fun t : Fin 14 × Fin 3 => n.childPacket (left j) t.1 t.2) =
      (fun t : Fin 14 × Fin 3 => n.childPacket (right j) t.1 t.2) := funext fun t => hChild t.1 t.2
  have hRetained : n.retainedPacket (left j) = n.retainedPacket (right j) := by
    funext r
    simp only [CCZTreeNode.retainedPacket,h j n hRank]
  have hPackets : n.retiredNodePackets (left j) = n.retiredNodePackets (right j) := by
    simp only [CCZTreeNode.retiredNodePackets,CCZTreeNode.honestNodePackets,hChildRange,hRetained]
  simpa only [RetiredAgree,hPackets] using hxy n hn

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
