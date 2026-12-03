import Theorems.Lem_QSampVerif_BrickworkFixedGateSlots
import Theorems.Lem_QSampVerif_FixedAdjacentPermutation

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity

theorem neighboringSlot_inBounds {n : ℕ} (π : Equiv.Perm (Fin n)) (s : ℕ × Bool)
    (hs : s ∈ fixedAdjacentSwitches (List.ofFn π)) : s.1+1 < n := by
  apply fixedAdjacentPositions_inBounds
  rw [← List.length_ofFn (f := π),← fixedAdjacentSwitches_positions]
  exact List.mem_map_of_mem hs

/-- Instantiate one slot of the fixed neighboring permutation network. -/
def expandPermutationSwitch {n : ℕ} (s : ℕ × Bool) (hs : s.1+1 < n) : List (Option (Instr (n+1))) :=
  fixedSecretControlledSwap (Fin.last n) ⟨s.1,by omega⟩ ⟨s.1+1,by omega⟩
    (by intro h; have hv := congrArg Fin.val h; change n = s.1 at hv; omega)
    (by intro h; have hv := congrArg Fin.val h; change n = s.1+1 at hv; omega)
    (by intro h; have hv := congrArg Fin.val h; change s.1 = s.1+1 at hv; omega) s.2

/-- All neighboring switches use the same spare control qubit. Each
switch restores that qubit before the subsequent public slot. -/
def fixedSecretPermutationSlots {n : ℕ} (π : Equiv.Perm (Fin n)) : List (Option (Instr (n+1))) :=
  let switches := fixedAdjacentSwitches (List.ofFn π)
  switches.attach.flatMap fun s => expandPermutationSwitch s.val (neighboringSlot_inBounds π s.val s.property)

theorem fixedSecretPermutationSlots_length {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (fixedSecretPermutationSlots π).length = (fixedAdjacentPositions n).length * 49 := by
  let switches := fixedAdjacentSwitches (List.ofFn π)
  let render (s : {s // s ∈ switches}) := expandPermutationSwitch s.val (neighboringSlot_inBounds π s.val s.property)
  have hRender (xs : List {s // s ∈ switches}) : (xs.flatMap render).length = xs.length * 49 := by
    induction xs with
    | nil => rfl
    | cons s rest ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
      simp only [render,expandPermutationSwitch,fixedSecretControlledSwap_length]
  have hPositions : switches.length = (fixedAdjacentPositions n).length := by
    have h := congrArg List.length (fixedAdjacentSwitches_positions (List.ofFn π))
    simpa only [switches,List.length_map,List.length_ofFn] using h
  change (switches.attach.flatMap render).length = _
  rw [hRender,List.length_attach,hPositions]

/-- Common public dimensions for the full private code permutation,
including the reused control and the two brickwork padding rows. -/
theorem fixedSecretPermutationCopyPlan_publicGeometry {n : ℕ} (π : Equiv.Perm (Fin n)) (color : Option Bool) :
    let p := fixedGateSlotCopyPlan (fixedSecretPermutationSlots π) color
    p.shape.rows = n+3 ∧
      p.shape.columns = 8*((fixedAdjacentPositions n).length*49*brickworkGateSlotStrips (n+1))+1 := by
  simp only [fixedGateSlotCopyPlan,fixedSecretPermutationSlots_length,and_self]

end QSampVerif
