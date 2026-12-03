import Theorems.Lem_QSampVerif_BrickworkTileBank
import Theorems.Lem_QSampVerif_BrickworkCnotEmission

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

def brickworkCnotTile (t : ℕ × Bool) : BrickworkTilePlacement :=
  (t.1,if t.2 then .upperCNOT else .lowerCNOT)

private def adjacentGatePlacements {rows : ℕ} : Instr rows → List BrickworkTilePlacement
  | .h i => [(i.val,.upperH)]
  | .s i => [(i.val,.upperT),(i.val,.upperT)]
  | .t i => [(i.val,.upperT)]
  | .x i => [(i.val,.upperH),(i.val,.upperT),(i.val,.upperT),(i.val,.upperT),(i.val,.upperT),(i.val,.upperH)]
  | .cnot i j h => [brickworkCnotTile (brickworkCnotPosition (.cnot i j h))]

private def hasLowerSpare {rows : ℕ} : Instr rows → Prop
  | .cnot .. => True
  | .h i | .s i | .t i | .x i => i.val+1 < rows

private theorem adjacentGatePlacements_eq {rows : ℕ} (hr : 2 ≤ rows) (g : Instr rows)
    (h : BrickworkAdjacent g) (hSpare : hasLowerSpare g) :
    (brickworkPairGate hr g h).tilePlacements = adjacentGatePlacements g := by
  cases g with
  | h i =>
    have e := brickworkPairGate_h_tile hr i hSpare
    simp only [BrickworkPairGate.tilePlacements,e.1,e.2,adjacentGatePlacements,List.map_cons,List.map_nil]
  | s i =>
    have e := brickworkPairGate_s_tile hr i hSpare
    simp only [BrickworkPairGate.tilePlacements,e.1,e.2,adjacentGatePlacements,List.map_cons,List.map_nil]
  | t i =>
    have e := brickworkPairGate_t_tile hr i hSpare
    simp only [BrickworkPairGate.tilePlacements,e.1,e.2,adjacentGatePlacements,List.map_cons,List.map_nil]
  | x i =>
    have e := brickworkPairGate_x_tile hr i hSpare
    simp only [BrickworkPairGate.tilePlacements,e.1,e.2,adjacentGatePlacements,List.map_cons,List.map_nil]
  | cnot i j hne =>
    have e := brickworkPairGate_cnot_tile hr i j hne h
    simp only [BrickworkPairGate.tilePlacements,e.1,e.2,adjacentGatePlacements,List.map_cons,List.map_nil,
      brickworkCnotTile,brickworkCnotPosition,decide_eq_true_eq]

private def isCnot {n : ℕ} : Instr n → Prop
  | .cnot .. => True
  | _ => False

private theorem swapInterval_isCnot {n : ℕ} (s d : ℕ) (h : s+d < n) :
    ∀ g ∈ brickworkSwapInterval s d h, isCnot g := by
  induction d using Nat.strong_induction_on generalizing s with
  | h d ih =>
    cases d with
    | zero => simp [brickworkSwapInterval]
    | succ d =>
      cases d with
      | zero =>
        rw [brickworkSwapInterval]
        simp [brickworkSwap,isCnot]
      | succ j =>
        rw [brickworkSwapInterval]
        simp only [List.mem_append]
        intro g hg
        rcases hg with (hEdge | hMiddle) | hEdge
        · simp only [brickworkSwap,List.mem_cons,List.not_mem_nil,or_false] at hEdge
          rcases hEdge with rfl | rfl | rfl <;> trivial
        · exact ih (j+1) (by omega) (s+1) (by omega) _ hMiddle
        · simp only [brickworkSwap,List.mem_cons,List.not_mem_nil,or_false] at hEdge
          rcases hEdge with rfl | rfl | rfl <;> trivial

private theorem routeCnot_isCnot {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    ∀ g ∈ brickworkRouteCNOT i j h, isCnot g := by
  have hSwap (a b : Fin n) : ∀ g ∈ brickworkWireSwap a b, isCnot g := by
    unfold brickworkWireSwap
    split
    · exact swapInterval_isCnot _ _ _
    · exact swapInterval_isCnot _ _ _
  intro g hg
  simp only [brickworkRouteCNOT,List.mem_append,List.mem_singleton] at hg
  rcases hg with (hA | rfl) | hB
  · exact hSwap _ _ _ hA
  · trivial
  · exact hSwap _ _ _ hB

private theorem placements_routedCnot {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    (brickworkRouteCNOT i j h).flatMap adjacentGatePlacements =
      (brickworkRoutedCnotTokens i.val j.val).map brickworkCnotTile := by
  rw [← brickworkRouteCNOT_tokens i j h,List.map_map]
  have hOne (g : Instr n) (hg : g ∈ brickworkRouteCNOT i j h) :
      adjacentGatePlacements g = [brickworkCnotTile (brickworkCnotPosition g)] := by
    have he := routeCnot_isCnot i j h g hg
    cases g <;> first | exact he.elim | rfl
  rw [List.flatMap_congr hOne]
  clear hOne
  induction brickworkRouteCNOT i j h with
  | nil => rfl
  | cons g gs ih => simp only [List.flatMap_cons,List.singleton_append,List.map_cons,Function.comp_apply,ih]

/-- The sparse tiles for one private native gate slot, before padding
that slot to the public maximum. -/
def brickworkGatePlacements {n : ℕ} : Option (Instr n) → List BrickworkTilePlacement
  | none => []
  | some (.cnot i j _) => (brickworkRoutedCnotTokens i.val j.val).map brickworkCnotTile
  | some g => adjacentGatePlacements g

private theorem brickworkPadded_one {n : ℕ} (g : Option (Instr n)) :
    (brickworkPaddedCircuit [g.toList]).flatten =
      g.toList.map (Steane.embedInstr (Fin.castLEEmb (Nat.le_add_right n 2))) := by
  simp [brickworkPaddedCircuit,Steane.embedCircuit]

private theorem padding_hasLowerSpare {n : ℕ} (g : Instr n) :
    ∀ a ∈ brickworkRouteInstruction (Steane.embedInstr (Fin.castLEEmb (Nat.le_add_right n 2)) g), hasLowerSpare a := by
  cases g with
  | cnot i j h =>
    intro a ha
    have hCnot := routeCnot_isCnot _ _ _ a ha
    cases a <;> first | exact hCnot.elim | trivial
  | h i | s i | t i | x i =>
    intro a ha
    have he := List.mem_singleton.mp ha
    subst a
    change i.val+1 < n+2
    exact Nat.lt_of_lt_of_le (Nat.succ_lt_succ i.isLt) (Nat.le_succ _)

/-- The compiler for one fixed gate slot places precisely the sparse
single-qubit tiles or the routed nearest-row CNOT tiles. -/
theorem brickworkCompiledPlacements_gateSlot {n : ℕ} (g : Option (Instr n)) :
    brickworkCompiledPlacements [g.toList] = brickworkGatePlacements g := by
  let c : Layered n := [g.toList]
  let r := brickworkNearestCircuit (brickworkPaddedCircuit c)
  have hSpare (a : Instr (n+2)) (ha : a ∈ r.flatten) : hasLowerSpare a := by
    have hFlat : r.flatten =
        (g.toList.map (Steane.embedInstr (Fin.castLEEmb (Nat.le_add_right n 2)))).flatMap brickworkRouteInstruction := by
      rw [show r = brickworkNearestCircuit (brickworkPaddedCircuit [g.toList]) from rfl,
        brickworkNearestCircuit_flatten,brickworkPadded_one]
    rw [hFlat] at ha
    obtain ⟨b,hb,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
    exact padding_hasLowerSpare x a ha
  change (brickworkRoutedProgram c).flatMap BrickworkPairGate.tilePlacements = _
  have hEq : (brickworkRoutedProgram c).flatMap BrickworkPairGate.tilePlacements =
      r.flatten.flatMap adjacentGatePlacements := by
    unfold brickworkRoutedProgram
    rw [List.flatMap_map]
    have hEach (p : {x // x ∈ r.flatten}) :
        (brickworkPairGate (by omega) p.val (by
          obtain ⟨l,hl,h⟩ := List.mem_flatten.mp p.property
          exact brickworkNearestCircuit_adjacency _ l hl p.val h)).tilePlacements =
        adjacentGatePlacements p.val :=
      adjacentGatePlacements_eq _ _ _ (hSpare p.val p.property)
    simp only [hEach]
    change ((r.flatten.attach.map fun a => adjacentGatePlacements a.val)).flatten =
      (r.flatten.map adjacentGatePlacements).flatten
    rw [List.attach_map_val]
  rw [hEq,show r = brickworkNearestCircuit (brickworkPaddedCircuit [g.toList]) from rfl,
    brickworkNearestCircuit_flatten,brickworkPadded_one]
  cases g with
  | none => rfl
  | some g =>
    cases g with
    | cnot i j h =>
      simp only [Option.toList_some,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        Steane.embedInstr,brickworkRouteInstruction,brickworkGatePlacements]
      exact placements_routedCnot _ _ _
    | h i | s i | t i | x i => rfl

end QSampVerif
