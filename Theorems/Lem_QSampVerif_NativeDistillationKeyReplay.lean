import Theorems.Lem_QSampVerif_NativeDistillationTreeOrder
import Theorems.Lem_QSampVerif_NativeDistillationPadUpdate

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity

private abbrev Key (n : ℕ) := (Fin n → ZMod 2) × (Fin n → ZMod 2)

/-- The live pad of a subtree depends on coordinate-wise sums of its
original leaf keys. These are the leaf offsets for either of the two
nonzero survivor strides in the Clifford propagation table. -/
def distillationSurvivorOffsets (stride : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | height+1 =>
    let previous := distillationSurvivorOffsets stride height
    previous ++ previous.map (fun x => stride*4^height+x)

def distillationReplayKey {n : ℕ} (pattern : Fin n → Bool) (leaves : ℕ → Key n)
    (first height : ℕ) : Key n :=
  (fun i => ((distillationSurvivorOffsets (if pattern i then 1 else 2) height).map
      (fun j => (leaves (first+j)).1 i)).sum,
   fun i => ((distillationSurvivorOffsets (if pattern i then 2 else 1) height).map
      (fun j => (leaves (first+j)).2 i)).sum)

@[simp] theorem distillationReplayKey_leaf {n : ℕ} (pattern : Fin n → Bool) (leaves : ℕ → Key n) (first : ℕ) :
    distillationReplayKey pattern leaves first 0 = leaves first := by
  simp [distillationReplayKey,distillationSurvivorOffsets]

private theorem replayCoordinate_succ (v : ℕ → ZMod 2) (stride first height : ℕ) :
    ((distillationSurvivorOffsets stride (height+1)).map (fun j => v (first+j))).sum =
      ((distillationSurvivorOffsets stride height).map (fun j => v (first+j))).sum +
      ((distillationSurvivorOffsets stride height).map (fun j => v (first+stride*4^height+j))).sum := by
  simp only [distillationSurvivorOffsets,List.map_append,List.map_map,List.sum_append,Function.comp_def,Nat.add_assoc]

/-- The computed live pad is precisely the original first-copy pad after
the mixed-control update at that node. Measured outcomes can affect
acceptance while the Clifford key replay depends only on the leaf keys. -/
theorem distillationReplayKey_succ {n : ℕ} (pattern : Fin n → Bool) (leaves : ℕ → Key n) (first height : ℕ) :
    let child (j : Fin 4) := distillationReplayKey pattern leaves (first+j.val*4^height) height
    let updated := mixedDistillationPadUpdate pattern ((fun j => (child j).1),(fun j => (child j).2))
    distillationReplayKey pattern leaves first (height+1) = (updated.1 0,updated.2 0) := by
  intro child updated
  apply Prod.ext
  · funext i
    change ((distillationSurvivorOffsets (if pattern i then 1 else 2) (height+1)).map
      (fun j => (leaves (first+j)).1 i)).sum = updated.1 0 i
    rw [replayCoordinate_succ (fun j => (leaves j).1 i) (if pattern i then 1 else 2) first height,
      show updated.1 0 i = _ from mixedDistillationPadUpdate_shift pattern _ 0 i]
    cases h : pattern i <;>
      simp [h,propagateXLabels,propagateZLabels,child,distillationReplayKey]
  · funext i
    change ((distillationSurvivorOffsets (if pattern i then 2 else 1) (height+1)).map
      (fun j => (leaves (first+j)).2 i)).sum = updated.2 0 i
    rw [replayCoordinate_succ (fun j => (leaves j).2 i) (if pattern i then 2 else 1) first height,
      show updated.2 0 i = _ from mixedDistillationPadUpdate_phase pattern _ 0 i]
    cases h : pattern i <;>
      simp [h,propagateXLabels,propagateZLabels,child,distillationReplayKey]

/-- The four pads supplied to a bottom-up native node use the same original
child addresses as its quantum circuit. -/
def FourTreeNode.replayedKeys {n depth : ℕ} (node : FourTreeNode depth) (pattern : Fin n → Bool)
    (leaves : ℕ → Key n) (j : Fin 4) : Key n :=
  distillationReplayKey pattern leaves (node.childLeaf j).val node.1.val

theorem FourTreeNode.replayedKeys_merge {n depth : ℕ} (node : FourTreeNode depth) (pattern : Fin n → Bool)
    (leaves : ℕ → Key n) :
    let k := node.replayedKeys pattern leaves
    let u := mixedDistillationPadUpdate pattern ((fun j => (k j).1),(fun j => (k j).2))
    (u.1 0,u.2 0) = distillationReplayKey pattern leaves (node.childLeaf 0).val (node.1.val+1) := by
  intro k u
  have hBase (j : Fin 4) : (node.childLeaf j).val = (node.childLeaf 0).val+j.val*4^node.1.val := by
    change node.2.val*4^(node.1.val+1)+j.val*4^node.1.val =
      (node.2.val*4^(node.1.val+1)+0*4^node.1.val)+j.val*4^node.1.val
    simp
  unfold u
  have he (j : Fin 4) : k j =
      distillationReplayKey pattern leaves ((node.childLeaf 0).val+j.val*4^node.1.val) node.1.val :=
    congrArg (fun x => distillationReplayKey pattern leaves x node.1.val) (hBase j)
  change ((mixedDistillationPadUpdate pattern ((fun j => (k j).1),(fun j => (k j).2))).1 0,
    (mixedDistillationPadUpdate pattern ((fun j => (k j).1),(fun j => (k j).2))).2 0) = _
  rw [show k = _ from funext he]
  exact (distillationReplayKey_succ pattern leaves (node.childLeaf 0).val node.1.val).symm

/-- A higher node reuses the exact Clifford-updated pad of the node whose
live first register supplies that child. -/
theorem FourTreeNode.replayedKeys_child {n depth : ℕ} (node : FourTreeNode depth) (pattern : Fin n → Bool)
    (leaves : ℕ → Key n) (j : Fin 4) (hLevel : 0 < node.1.val) :
    ∃ p : FourTreeNode depth, p.1.val+1 = node.1.val ∧
      let ks := p.replayedKeys pattern leaves
      let update := mixedDistillationPadUpdate pattern ((fun k => (ks k).1),(fun k => (ks k).2))
      (update.1 0,update.2 0) = node.replayedKeys pattern leaves j := by
  obtain ⟨p,hHeight,hAddress⟩ := fourTreeChild_root node j hLevel
  refine ⟨p,hHeight,?_⟩
  dsimp only
  rw [p.replayedKeys_merge pattern leaves]
  exact congrArg₂ (distillationReplayKey pattern leaves) (congrArg Fin.val hAddress) hHeight

end QSampVerif.Distillation
