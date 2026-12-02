import Theorems.Lem_QSampVerif_BrickworkPlacement

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- A gate confined to two adjacent rows. The upper row also specifies the
parity of the public vertical-edge matching carrying the gate. -/
structure BrickworkPairGate (rows : ℕ) where
  upper : Fin (rows - 1)
  instr : Instr 2

/-- The actual circuit wires occupied by one adjacent pair. -/
def consecutiveBrickworkWires {rows : ℕ} (upper : Fin (rows - 1)) : Fin 2 ↪ Fin rows where
  toFun i := ⟨upper.val + i.val, by have := upper.isLt; have := i.isLt; omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have hv := congrArg Fin.val h
    change upper.val + i.val = upper.val + j.val at hv
    omega

def BrickworkPairGate.native {rows : ℕ} (g : BrickworkPairGate rows) : Instr rows :=
  Steane.embedInstr (consecutiveBrickworkWires g.upper) g.instr

private def onRow {rows : ℕ} (hRows : 2 ≤ rows) (i : Fin rows) (g : Fin 2 → Instr 2) :
    BrickworkPairGate rows :=
  if h : i.val + 1 < rows then ⟨⟨i.val, by omega⟩, g 0⟩
  else ⟨⟨i.val - 1, by have := i.isLt; omega⟩, g 1⟩

private theorem onRow_native {rows : ℕ} (hRows : 2 ≤ rows) (i : Fin rows)
    (g : Fin 2 → Instr 2) (G : Fin rows → Instr rows)
    (hg : ∀ (e : Fin 2 ↪ Fin rows) j, Steane.embedInstr e (g j) = G (e j)) :
    (onRow hRows i g).native = G i := by
  unfold onRow
  split
  · rw [BrickworkPairGate.native, hg]
    rfl
  · rw [BrickworkPairGate.native, hg]
    congr 1
    apply Fin.ext
    change i.val - 1 + 1 = i.val
    have := i.isLt
    omega

private def onAdjacentCNOT {rows : ℕ} (i j : Fin rows)
    (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) : BrickworkPairGate rows :=
  if hij : i.val + 1 = j.val then
    ⟨⟨i.val, by have := j.isLt; omega⟩, .cnot 0 1 (by decide)⟩
  else
    ⟨⟨j.val, by have := i.isLt; omega⟩, .cnot 1 0 (by decide)⟩

private theorem onAdjacentCNOT_native {rows : ℕ} (i j : Fin rows) (hij : i ≠ j)
    (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    (onAdjacentCNOT i j h).native = .cnot i j hij := by
  unfold onAdjacentCNOT
  split
  · rename_i hNext
    change Instr.cnot _ _ _ = _
    have ha : consecutiveBrickworkWires (rows := rows) ⟨i.val, by have := j.isLt; omega⟩ 0 = i := rfl
    have hb : consecutiveBrickworkWires (rows := rows) ⟨i.val, by have := j.isLt; omega⟩ 1 = j := Fin.ext hNext
    congr 1
  · rename_i hNext
    have hRev := h.resolve_left hNext
    change Instr.cnot _ _ _ = _
    have ha : consecutiveBrickworkWires (rows := rows) ⟨j.val, by have := i.isLt; omega⟩ 1 = i := Fin.ext hRev
    have hb : consecutiveBrickworkWires (rows := rows) ⟨j.val, by have := i.isLt; omega⟩ 0 = j := rfl
    congr 1

/-- Assign a native nearest-row gate to a concrete public row pair. -/
def brickworkPairGate {rows : ℕ} (hRows : 2 ≤ rows) (g : Instr rows)
    (hg : BrickworkAdjacent g) : BrickworkPairGate rows :=
  match g with
  | .h i => onRow hRows i .h
  | .s i => onRow hRows i .s
  | .t i => onRow hRows i .t
  | .x i => onRow hRows i .x
  | .cnot i j _ => onAdjacentCNOT i j hg

theorem brickworkPairGate_native {rows : ℕ} (hRows : 2 ≤ rows) (g : Instr rows) (hg : BrickworkAdjacent g) :
    (brickworkPairGate hRows g hg).native = g := by
  cases g
  · exact onRow_native hRows _ _ _ (fun _ _ => rfl)
  · exact onRow_native hRows _ _ _ (fun _ _ => rfl)
  · exact onRow_native hRows _ _ _ (fun _ _ => rfl)
  · exact onRow_native hRows _ _ _ (fun _ _ => rfl)
  · exact onAdjacentCNOT_native _ _ _ hg

/-- Physical row count after adding two spare rows. Every original row can be
placed in an adjacent pair, including when the input has zero or one wire. -/
def brickworkPaddedCircuit {n : ℕ} (c : Layered n) : Layered (n + 2) :=
  Steane.embedCircuit (Fin.castLEEmb (Nat.le_add_right n 2)) c

def brickworkRoutedProgram {n : ℕ} (c : Layered n) : List (BrickworkPairGate (n + 2)) :=
  let r := brickworkNearestCircuit (brickworkPaddedCircuit c)
  r.flatten.attach.map fun g => brickworkPairGate (by omega) g.val (by
    obtain ⟨l, hl, hg⟩ := List.mem_flatten.mp g.property
    exact brickworkNearestCircuit_adjacency _ l hl g.val hg)

theorem brickworkRoutedProgram_native {n : ℕ} (c : Layered n) :
    (brickworkRoutedProgram c).map BrickworkPairGate.native =
      (brickworkNearestCircuit (brickworkPaddedCircuit c)).flatten := by
  simp [brickworkRoutedProgram, List.map_map, Function.comp_def, brickworkPairGate_native]

theorem brickworkRoutedProgram_length {n : ℕ} (c : Layered n) :
    (brickworkRoutedProgram c).length ≤ (12 * (n + 2) + 1) * numInstr c := by
  have hpad : numInstr (brickworkPaddedCircuit c) = numInstr c := by
    simp [brickworkPaddedCircuit, Steane.embedCircuit, numInstr, List.map_map, Function.comp_def]
  rw [← hpad]
  simpa only [brickworkRoutedProgram, List.length_map, List.length_attach, List.length_flatten, numInstr] using
    brickworkNearestCircuit_numInstr_le (brickworkPaddedCircuit c)

end QSampVerif
