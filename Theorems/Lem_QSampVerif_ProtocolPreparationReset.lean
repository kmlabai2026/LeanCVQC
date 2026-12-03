import Theorems.Lem_QSampVerif_ProtocolPreparationCircuits
import Theorems.Lem_QSampVerif_ProtocolPreparationReadout
import Theorems.Lem_QSampVerif_PreparationProductReset

set_option autoImplicit false

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity TrapCopy MBQCPadWord
open scoped Classical

noncomputable section

/-- The selected reset coordinates are the data and zero-trap quarters
of each original authenticated block, in the original slot order. -/
def resetWires (k : PreparationTreeKind) (v : ℕ) : List (Fin (k.physicalWires v)) :=
  (List.ofFn fun j : Fin k.logicalWires => List.ofFn fun i : Fin (2*7^v) =>
    k.physicalBlock v j (Fin.castLE (by omega) i)).flatten

theorem inputReset_eq_resetWires (k : PreparationTreeKind) (v : ℕ) :
    k.inputReset v = (k.resetWires v).map Instr.h := by
  unfold inputReset resetWires
  simp only [List.map_flatten,List.map_ofFn,Function.comp_def]
  rfl

theorem resetWires_nodup (k : PreparationTreeKind) (v : ℕ) : (k.resetWires v).Nodup := by
  let localWires (j : Fin k.logicalWires) := List.ofFn fun i : Fin (2*7^v) =>
    k.physicalBlock v j (Fin.castLE (by omega) i)
  change (List.ofFn localWires).flatten.Nodup
  rw [List.ofFn_eq_map,← List.flatMap_def]
  apply List.nodup_flatMap.mpr
  refine ⟨fun j _ => List.nodup_ofFn.mpr ((k.physicalBlock v j).injective.comp (Fin.castLE_injective _)),?_⟩
  apply (List.nodup_finRange _).imp
  intro j l h w hj hl
  obtain ⟨a,ha⟩ := List.mem_ofFn.mp hj
  obtain ⟨b,hb⟩ := List.mem_ofFn.mp hl
  have hVal := congrArg Fin.val (ha.trans hb.symm)
  change (finProdFinEquiv (j,Fin.castLE _ a)).val = (finProdFinEquiv (l,Fin.castLE _ b)).val at hVal
  exact h (congrArg Prod.fst (finProdFinEquiv.injective (Fin.ext hVal)))

/-- The reset instructions initialize the actual data and zero traps and
leave the plus traps and common control in their original plus states. -/
theorem run_inputReset (k : PreparationTreeKind) (v : ℕ) :
    runLayer (k.inputReset v) (MBQCRecordedCopy.plusRows (k.physicalWires v)) =
      wireProduct (fun j => if j ∈ k.resetWires v then Pi.single false 1 else equatorialState 0) := by
  rw [k.inputReset_eq_resetWires]
  exact runLayer_hadamardReset _ (k.resetWires_nodup v)

/-- The common control follows all authenticated data blocks and is
therefore untouched at the end of the original reset instructions. -/
theorem resetWires_control_off (k : PreparationTreeKind) (v : ℕ) :
    (Fin.last (k.resourceRows v) : Fin (k.physicalWires v)) ∉ k.resetWires v := by
  intro h
  obtain ⟨block,hBlock,hWithin⟩ := List.mem_flatten.mp h
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hBlock
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hWithin
  have hBound := (finProdFinEquiv (j,Fin.castLE (by omega) i) : Fin (k.logicalWires*(3*7^v))).isLt
  have hVal := congrArg Fin.val hi
  change (finProdFinEquiv (j,Fin.castLE _ i)).val = k.logicalWires*(3*7^v) at hVal
  exact (Nat.ne_of_lt hBound) hVal

end

end QSampVerif.PreparationTreeKind
