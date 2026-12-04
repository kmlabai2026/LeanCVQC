import Theorems.Lem_QSampVerif_ProtocolCCZControlLookup
import Theorems.Lem_QSampVerif_CCZNativeGlobalPlacement
import Theorems.Lem_QSampVerif_ProtocolFourRosterReplay

set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity Distillation HNTest.NativeMeasurement
open scoped Classical

private abbrev Control (depth : ℕ) := CCZTreeNode depth × Fin 14 × Fin 3
private abbrev Roster (depth : ℕ) (before after : List PreparationTreeKind) :=
  Fin (cczGlobalJobs depth before after).length

private def originalOrderAux (i : Fin 14) (g : Fin 3) : CCZPreparedAuxPacket :=
  .inr (.inr (.inr (finProdFinEquiv (i,g),((false,false,false,0),0))))

private theorem originalOrderAux_job (i : Fin 14) (g : Fin 3) :
    (originalOrderAux i g).job.val = 229 + (finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42) (i,g) := rfl

/-- One original order bit belongs to each actual ordered gadget job.
Distinct native tree controls occupy distinct entries of the full
preparation roster. -/
def originalCCZGadgetOrderJobs (depth : ℕ) (before after : List PreparationTreeKind) :
    Control depth ↪ Roster depth before after where
  toFun c := cczGlobalAuxJob before after c.1 (originalOrderAux c.2.1 c.2.2)
  inj' := by
    rintro ⟨node,i,g⟩ ⟨next,j,h⟩ he
    have hv := congrArg Fin.val he
    change (cczGlobalAuxJob before after node (originalOrderAux i g)).val =
      (cczGlobalAuxJob before after next (originalOrderAux j h)).val at hv
    simp only [cczGlobalAuxJob_val,cczNodeRosterBase,CCZPreparedAuxPacket.cczDistillationNodeJobs_length,originalOrderAux_job] at hv
    let e : Fin 14 × Fin 3 ≃ Fin 42 := finProdFinEquiv
    have hi := (e (i,g)).isLt
    have hj := (e (j,h)).isLt
    change before.length+cczEvaluationJobs.length+271*(cczTreeNodeOrdinal node).val+(229+(e (i,g)).val) =
      before.length+cczEvaluationJobs.length+271*(cczTreeNodeOrdinal next).val+(229+(e (j,h)).val) at hv
    have hn : (cczTreeNodeOrdinal node).val = (cczTreeNodeOrdinal next).val := by omega
    have hSlot : (e (i,g)).val = (e (j,h)).val := by omega
    exact Prod.ext (cczTreeNodeOrdinal_injective depth (Fin.ext hn)) (e.injective (Fin.ext hSlot))

theorem originalCCZGadgetOrderJobs_at (depth : ℕ) (before after : List PreparationTreeKind)
    (node : CCZTreeNode depth) (i : Fin 14) (g : Fin 3) :
    (originalCCZGadgetOrderJobs depth before after (node,i,g)).val =
      cczUseControlJob (CCZGlobalPreparationLayout.firstNodeJob before node) i g := by
  change (cczGlobalAuxJob before after node (originalOrderAux i g)).val = _
  rw [cczGlobalAuxJob_val,originalOrderAux_job]
  unfold cczUseControlJob CCZGlobalPreparationLayout.firstNodeJob
  omega

private abbrev Other (depth : ℕ) (before after : List PreparationTreeKind) :=
  {j : Roster depth before after // j ∉ Set.range (originalCCZGadgetOrderJobs depth before after)}

/-- Separate the actual original control order bits from every other
job's bit in the full original prior, keeping their job addresses. -/
noncomputable def originalCCZGadgetOrderTape (depth : ℕ) (before after : List PreparationTreeKind) :
    (Roster depth before after → Bool) ≃ (Control depth → Bool) × (Other depth before after → Bool) := by
  classical
  let e := originalCCZGadgetOrderJobs depth before after
  let rest := @Equiv.sumCompl (Roster depth before after) (Set.range (⇑e)) (Classical.decPred _)
  let s := ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl (Other depth before after))).trans
    rest
  exact (Equiv.arrowCongr s.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ Bool)

theorem originalCCZGadgetOrderTape_at (depth : ℕ) (before after : List PreparationTreeKind)
    (d : Roster depth before after → Bool) (node : CCZTreeNode depth) (i : Fin 14) (g : Fin 3) :
    (originalCCZGadgetOrderTape depth before after d).1 (node,i,g) =
      (List.ofFn d).getD (cczUseControlJob (CCZGlobalPreparationLayout.firstNodeJob before node) i g) false := by
  let j := originalCCZGadgetOrderJobs depth before after (node,i,g)
  have hj : j.val < (List.ofFn d).length := by simpa only [List.length_ofFn] using j.isLt
  change d j = _
  rw [← originalCCZGadgetOrderJobs_at depth before after node i g]
  rw [List.getD_eq_getElem _ _ hj,List.getElem_ofFn]

/-- The selected control coordinate reads the order extracted by the
original Four roster parser at the exact original job. -/
theorem originalCCZGadgetOrderTape_originalSecrets (depth : ℕ) (before after : List PreparationTreeKind)
    (tapes : List Str) (node : CCZTreeNode depth) (i : Fin 14) (g : Fin 3) :
    let order := FourRosterReplay.secrets tapes
    let d (j : Roster depth before after) := order.getD j.val false
    (originalCCZGadgetOrderTape depth before after d).1 (node,i,g) =
      order.getD (cczUseControlJob (CCZGlobalPreparationLayout.firstNodeJob before node) i g) false := by
  intro order d
  change order.getD (originalCCZGadgetOrderJobs depth before after (node,i,g)).val false = _
  rw [originalCCZGadgetOrderJobs_at]

/-- A uniformly sampled original order table separates into the two
independent uniform banks before any acceptance reweighting. -/
theorem originalCCZGadgetOrderTape_average (depth : ℕ) (before after : List PreparationTreeKind)
    (f : (Control depth → Bool) → (Other depth before after → Bool) → ℝ) :
    let E := originalCCZGadgetOrderTape depth before after
    let I := Roster depth before after → Bool
    let A := Control depth → Bool
    let B := Other depth before after → Bool
    (Fintype.card I : ℝ)⁻¹ * (∑ d : I, f (E d).1 (E d).2) =
      (Fintype.card A : ℝ)⁻¹ * ∑ a : A, (Fintype.card B : ℝ)⁻¹ * ∑ b : B, f a b := by
  intro E I A B
  rw [Equiv.sum_comp E (fun x => f x.1 x.2),Fintype.card_congr E,Fintype.card_prod,Nat.cast_mul,
    Fintype.sum_prod_type,mul_inv_rev,← Finset.mul_sum]
  ac_rfl

end QSampVerif.TriorthogonalCCZ
