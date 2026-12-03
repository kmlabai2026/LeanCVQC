import Theorems.Lem_QSampVerif_CCZNativeTreeTargetHandoff
import Theorems.Lem_QSampVerif_NativePreparedBlockComposition

set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 4400000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (member : CCZPublicMembers depth) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v))
    (R : ∀ n, HonestPlacedNodeReplay (v := v) n member split tracks π)
    (leafKeys : Fin (14^depth) → RegisterKeys v 3)

def physicalRootSeed : QState ambient := fun x =>
  P.treeLiveAmplitude member split tracks π R leafKeys [] x *
    P.treeFreshAmplitude member split tracks π R (cczTreeNodeOrder depth) x

theorem physicalRootSeed_within :
    SupportedWithin (Set.range P.place) (P.physicalRootSeed member split tracks π R leafKeys) := by
  intro x y h
  unfold physicalRootSeed
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro a _
    unfold treeSourceColumn
    apply congrArg
    funext r p
    exact congrArg packetBit (h _ ⟨(a.packet member r,finProdFinEquiv p),rfl⟩)
  · unfold treeFreshAmplitude
    apply congrArg List.prod
    apply List.map_congr_left
    intro node _
    apply P.honestPlacedNodeFresh_owned_congr node member split tracks π (R node)
    intro a p
    exact h _ ⟨(.inr (node,a),p),rfl⟩

theorem physicalRootKept_within (hDepth : 0 < depth) :
    SupportedWithin (Set.range P.place)
      (P.honestNodeKeptColumn (cczTreeRoot hDepth) member split tracks π (R (cczTreeRoot hDepth))) := by
  intro x y h
  unfold honestNodeKeptColumn
  apply congrArg
  funext r p
  exact congrArg packetBit (h _ ⟨((cczTreeRoot hDepth).retainedPacket member r,finProdFinEquiv p),rfl⟩)

/-- The strict tree is a local transformation of its physical original
resource block. The accumulated reports remain in a residue that
depends only on the block and ignores any other requested active wires. -/
theorem physicalRootBlock_step (hDepth : 0 < depth) (active : Set (Fin ambient))
    (hActive : active ∩ Set.range P.place ⊆ P.treeTargetWires member hDepth)
    (hKeys : ∀ n i, childInitialKeys n member split tracks π (R n) i =
      treeSourceKeys member split tracks π R leafKeys (n.childSource i))
    (external : QState ambient) (hExternal : SupportedAwayFrom (Set.range P.place) external) :
    ∃ ρ : QState ambient, SupportedWithin (Set.range P.place) ρ ∧ SupportedAwayFrom active ρ ∧
      P.honestTreePrefix member split tracks π R (cczTreeNodeOrder depth).length
        (fun x => P.physicalRootSeed member split tracks π R leafKeys x * external x) =
      fun x => P.honestNodeKeptColumn (cczTreeRoot hDepth) member split tracks π (R (cczTreeRoot hDepth)) x *
        (ρ x * external x) := by
  have hExt : P.TreeExternal member external := by
    intro node x y h
    apply hExternal x y
    intro w hw
    apply h
    rintro ⟨p,q,_,rfl⟩
    exact hw ⟨(p,q),rfl⟩
  obtain ⟨ρ,hρ,hOut⟩ := P.honestTreePrefix_root_factor member split tracks π R leafKeys hDepth external hExt hKeys
  refine ⟨ρ,?_,?_,?_⟩
  · intro x y h
    apply hρ
    intro node _ p q _
    exact h _ ⟨(p,q),rfl⟩
  · have hFrozen := P.residue_ignores_targetWires member hDepth ρ hρ
    intro x y h
    let intermediate : Qubits ambient := fun w => if w ∈ Set.range P.place then y w else x w
    have hLeft : ρ x = ρ intermediate := by
      apply hFrozen
      intro w hw
      by_cases hIn : w ∈ Set.range P.place
      · have hOff : w ∉ active := fun hOn => hw (hActive ⟨hOn,hIn⟩)
        exact (h w hOff).trans (if_pos hIn).symm
      · exact (if_neg hIn).symm
    have hRight : ρ intermediate = ρ y := by
      apply hρ
      intro node _ p q _
      exact if_pos ⟨(p,q),rfl⟩
    exact hLeft.trans hRight
  · convert hOut using 2
    funext x
    unfold treeFrontierState physicalRootSeed
    simp only [one_mul,mul_assoc]

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
