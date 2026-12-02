import Definitions.QSampVerif_SteaneEncoder
import Theorems.Lem_QSampVerif_NativeLiteralMatch

set_option autoImplicit false

namespace QSampVerif.NativeProgramInterpreter

open QAlgorithms QAlgorithms.Complexity

/-- Data, equally padded input slots, and reusable literal matcher workspace. -/
def width (n slots bits : ℕ) : ℕ := n + slots * bits + bits + 5

private def workspaceStart (n slots bits : ℕ) : ℕ := n + slots * bits

def dataWire (n slots bits : ℕ) : Fin n ↪ Fin (width n slots bits) :=
  Fin.castLEEmb (by simp only [width]; omega)

/-- Slot wires are ordered first by record and then by bit position. -/
def recordWire (n slots bits : ℕ) (s : Fin slots) (j : Fin bits) : Fin (width n slots bits) :=
  ⟨n + s.val * bits + j.val, by
    have h₁ := Nat.mul_le_mul_right bits (Nat.succ_le_of_lt s.isLt)
    have h₂ := j.isLt
    rw [Nat.succ_mul] at h₁
    simp only [width]
    omega⟩

def selectionWire (n slots bits : ℕ) : Fin (width n slots bits) :=
  ⟨workspaceStart n slots bits, by simp only [width, workspaceStart]; omega⟩

def carryWire (n slots bits : ℕ) : Fin (bits + 2) ↪ Fin (width n slots bits) where
  toFun i := ⟨workspaceStart n slots bits + 1 + i.val, by
    have hi := i.isLt
    simp only [width, workspaceStart]
    omega⟩
  inj' i j h := by
    have hVal := congrArg Fin.val h
    change workspaceStart n slots bits + 1 + i.val = workspaceStart n slots bits + 1 + j.val at hVal
    exact Fin.ext (by omega)

def zeroWire (n slots bits : ℕ) : Fin (width n slots bits) :=
  ⟨workspaceStart n slots bits + bits + 3, by simp only [width, workspaceStart]; omega⟩

def borrowWire (n slots bits : ℕ) : Fin (width n slots bits) :=
  ⟨workspaceStart n slots bits + bits + 4, by simp only [width, workspaceStart]; omega⟩

private theorem recordBefore {n slots bits : ℕ} (s : Fin slots) (j : Fin bits) :
    (recordWire n slots bits s j).val < workspaceStart n slots bits := by
  have h₁ := Nat.mul_le_mul_right bits (Nat.succ_le_of_lt s.isLt)
  have h₂ := j.isLt
  rw [Nat.succ_mul] at h₁
  simp only [recordWire, workspaceStart]
  omega

private theorem recordAfter {n slots bits : ℕ} (s : Fin slots) (j : Fin bits) :
    n ≤ (recordWire n slots bits s j).val := by
  simp only [recordWire]
  omega

/-- The static dispatch table may contain different opcodes for each record slot.
A padding opcode can be represented by an absent row. -/
structure Row (n slots bits : ℕ) where
  slot : Fin slots
  code : Fin bits → Bool
  gate : Instr n

private def pattern {n slots bits : ℕ} (row : Row n slots bits) : List (Fin (width n slots bits) × Bool) :=
  List.ofFn fun j => (recordWire n slots bits row.slot j, row.code j)

private theorem patternLength {n slots bits : ℕ} (row : Row n slots bits) :
    ((pattern row ++ [(selectionWire n slots bits, true)]).length + 1) = bits + 2 := by
  simp [pattern]

private theorem beforeWorkspace {n slots bits : ℕ} (row : Row n slots bits) (t : Fin (width n slots bits) × Bool)
    (ht : t ∈ pattern row ++ [(selectionWire n slots bits, true)]) :
    t.1.val ≤ workspaceStart n slots bits := by
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    exact (recordBefore row.slot j).le
  · have h := List.mem_singleton.mp ht
    subst t
    exact le_rfl

private def layout {n slots bits : ℕ} (row : Row n slots bits) : NativeLiteralMatch.Layout (width n slots bits) where
  pattern := pattern row
  target := selectionWire n slots bits
  zero := zeroWire n slots bits
  borrow := borrowWire n slots bits
  flags := ((Fin.castOrderIso (patternLength row)).toEquiv.toEmbedding).trans (carryWire n slots bits)
  zero_ne_borrow := by
    intro h
    have he := congrArg Fin.val h
    simp only [zeroWire, borrowWire] at he
    omega
  flags_ne_zero j := by
    intro h
    have he := congrArg Fin.val h
    change workspaceStart n slots bits + 1 + j.val = workspaceStart n slots bits + bits + 3 at he
    have hj := (Fin.cast (patternLength row) j).isLt
    change j.val < bits + 2 at hj
    omega
  flags_ne_borrow j := by
    intro h
    have he := congrArg Fin.val h
    change workspaceStart n slots bits + 1 + j.val = workspaceStart n slots bits + bits + 4 at he
    have hj := (Fin.cast (patternLength row) j).isLt
    change j.val < bits + 2 at hj
    omega
  data_ne_zero t ht := by
    intro h
    have he := congrArg Fin.val h
    have ht' := beforeWorkspace row t ht
    simp only [zeroWire] at he
    omega
  data_ne_borrow t ht := by
    intro h
    have he := congrArg Fin.val h
    have ht' := beforeWorkspace row t ht
    simp only [borrowWire] at he
    omega
  data_ne_flags t ht j := by
    intro h
    have he := congrArg Fin.val h
    have ht' := beforeWorkspace row t ht
    change t.1.val = workspaceStart n slots bits + 1 + j.val at he
    omega
  pattern_ne_target t ht := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    intro h
    have he := congrArg Fin.val h
    have hj := recordBefore (n := n) row.slot j
    simp only [selectionWire] at he
    omega

private theorem embedSupport {n slots bits : ℕ} (g : Instr n) (j : Fin (width n slots bits)) :
    j ∈ (Steane.embedInstr (dataWire n slots bits) g).support → j.val < n := by
  intro hj
  have hi (i : Fin n) : (dataWire n slots bits i).val < n := i.isLt
  cases g with
  | h i =>
    have h : j = dataWire n slots bits i := by simpa [Steane.embedInstr, Instr.support] using hj
    exact h ▸ hi i
  | s i =>
    have h : j = dataWire n slots bits i := by simpa [Steane.embedInstr, Instr.support] using hj
    exact h ▸ hi i
  | t i =>
    have h : j = dataWire n slots bits i := by simpa [Steane.embedInstr, Instr.support] using hj
    exact h ▸ hi i
  | x i =>
    have h : j = dataWire n slots bits i := by simpa [Steane.embedInstr, Instr.support] using hj
    exact h ▸ hi i
  | cnot i k hik =>
    have h : j = dataWire n slots bits i ∨ j = dataWire n slots bits k := by
      simpa [Steane.embedInstr, Instr.support] using hj
    rcases h with rfl | rfl
    · exact hi i
    · exact hi k

private theorem outsideSupport {n slots bits : ℕ} (g : Instr n) (j : Fin (width n slots bits))
    (hj : n ≤ j.val) : j ∉ (Steane.embedInstr (dataWire n slots bits) g).support :=
  fun h => (Nat.not_lt_of_ge hj) (embedSupport g j h)

private def instantiate {n slots bits : ℕ} (row : Row n slots bits) :
    NativeLiteralMatch.MatchedInstruction (width n slots bits) where
  layout := layout row
  gate := Steane.embedInstr (dataWire n slots bits) row.gate
  targetFree := outsideSupport row.gate _ (by simp [layout, selectionWire, workspaceStart])
  zeroFree := outsideSupport row.gate _ (by
    simp only [layout, zeroWire, workspaceStart]
    omega)
  flagsFree j := outsideSupport row.gate _ (by
    change n ≤ workspaceStart n slots bits + 1 + j.val
    simp only [workspaceStart]
    omega)
  patternFree t ht := outsideSupport row.gate _ (by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    exact recordAfter row.slot j)

/-- Every slot comparison reuses precisely these clean ancillary wires. The borrowed
wire is unconstrained. -/
def dirty {n slots bits : ℕ} (x : Qubits (width n slots bits)) : Prop :=
  (x (zeroWire n slots bits) = true ∨ ∃ j, x (carryWire n slots bits j) = true) ∨
    x (selectionWire n slots bits) = true

private theorem sameWorkspace {n slots bits : ℕ} (row : Row n slots bits)
    (x : Qubits (width n slots bits)) :
    dirty (n := n) (slots := slots) (bits := bits) x ↔
      NativeLiteralMatch.dirty (layout row) x ∨ x (layout row).target = true := by
  have hFlags : (∃ j, x (carryWire n slots bits j) = true) ↔ (∃ j, x ((layout row).flags j) = true) := by
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨(Fin.castOrderIso (patternLength row)).symm j, hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨Fin.cast (patternLength row) j, hj⟩
  simp only [dirty, NativeLiteralMatch.dirty, layout]
  rw [hFlags]
  rfl

/-- The padded record is decoded from the wire values inside the circuit. -/
def readRecord {n slots bits : ℕ} (x : Qubits (width n slots bits)) (s : Fin slots) : Fin bits → Bool :=
  x ∘ recordWire n slots bits s

theorem matches_iff {n slots bits : ℕ} (row : Row n slots bits) (x : Qubits (width n slots bits)) :
    NativeLiteralMatch.patternMatches (layout row) x = true ↔ readRecord (n := n) x row.slot = row.code := by
  rw [NativeLiteralMatch.patternMatches, List.all_eq_true]
  constructor
  · intro h
    funext j
    have hj : (recordWire n slots bits row.slot j, row.code j) ∈ (layout row).pattern :=
      List.mem_ofFn.mpr ⟨j, rfl⟩
    have eq := h _ hj
    exact beq_iff_eq.mp eq
  · intro h t ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    exact beq_iff_eq.mpr (congrFun h j)

private theorem allDataFree {n slots bits : ℕ} (a b : Row n slots bits)
    (t : Fin (width n slots bits) × Bool) (ht : t ∈ (instantiate a).layout.pattern) :
    t.1 ∉ (instantiate b).gate.support := by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
  exact outsideSupport b.gate _ (recordAfter a.slot j)

/-- The static circuit can interpret a whole padded bounded native program. Rows are
executed in order, so grouping consecutive alternatives by slot gives instruction order. -/
def circuit {n slots bits : ℕ} (table : List (Row n slots bits)) : Layered (width n slots bits) :=
  NativeLiteralMatch.tableCircuit (table.map instantiate)

theorem circuit_eq_rows {n slots bits : ℕ} (table : List (Row n slots bits)) :
    circuit table = table.flatMap (fun row => circuit [row]) := by
  simp [circuit, NativeLiteralMatch.tableCircuit, List.flatMap_map]

/-- Numerical placement of a one-slot lookup's data, record, and shared
workspace wires in a parallel table. -/
def lookupRowWire (n bits i j : ℕ) : ℕ :=
  if j = 0 then i
  else if j < 1 + bits then n + i * bits + (j - 1)
  else n + n * bits + (j - (1 + bits))

private theorem lookupRowWire_limit (n bits : ℕ) (i : Fin n) (j : Fin (width 1 1 bits)) :
    lookupRowWire n bits i j < width n n bits := by
  have hLast := Nat.mul_le_mul_right bits (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at hLast
  have hi := i.isLt
  have hj := j.isLt
  simp only [width, Nat.one_mul] at hj ⊢
  unfold lookupRowWire
  split
  · omega
  · split <;> omega

/-- Ordered injection for one literal lookup at a given parallel output index. -/
def lookupRowEmbedding (n bits : ℕ) (i : Fin n) : Fin (width 1 1 bits) ↪ Fin (width n n bits) :=
  ⟨fun j => ⟨lookupRowWire n bits i j, lookupRowWire_limit n bits i j⟩, by
    apply StrictMono.injective
    intro j k hjk
    change lookupRowWire n bits i j < lookupRowWire n bits i k
    have hLast := Nat.mul_le_mul_right bits (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hLast
    have hi := i.isLt
    have hlt : j.val < k.val := hjk
    by_cases hjZero : j.val = 0
    · have hkZero : k.val ≠ 0 := by omega
      simp only [lookupRowWire, if_pos hjZero, if_neg hkZero]
      split <;> omega
    · have hkZero : k.val ≠ 0 := by omega
      simp only [lookupRowWire, if_neg hjZero, if_neg hkZero]
      split
      · split <;> omega
      · have hkLarge : ¬k.val < 1 + bits := by omega
        rw [if_neg hkLarge]
        omega⟩

/-- Fixed circuit template implementing one literal match and controlled flip. -/
def lookupRowTemplate {bits : ℕ} (code : Fin bits → Bool) : Layered (width 1 1 bits) :=
  circuit [⟨0, code, .x 0⟩]

theorem lookupRow_eq_template {n bits : ℕ} (i : Fin n) (code : Fin bits → Bool) :
    circuit [⟨i, code, .x i⟩] = Steane.embedCircuit (lookupRowEmbedding n bits i) (lookupRowTemplate code) := by
  let e := lookupRowEmbedding n bits i
  have hData : e (dataWire 1 1 bits 0) = dataWire n n bits i := rfl
  have hRecord (j : Fin bits) : e (recordWire 1 1 bits 0 j) = recordWire n n bits i j := by
    have hj := j.isLt
    apply Fin.ext
    change lookupRowWire n bits i (1 + (0 : ℕ) * bits + j.val) = n + i.val * bits + j.val
    simp only [Nat.zero_mul, Nat.add_zero]
    rw [lookupRowWire, if_neg (by omega), if_pos (by omega)]
    omega
  have hSelect : e (selectionWire 1 1 bits) = selectionWire n n bits := by
    apply Fin.ext
    change lookupRowWire n bits i (1 + 1 * bits) = n + n * bits
    simp [lookupRowWire]
  have hZero : e (zeroWire 1 1 bits) = zeroWire n n bits := by
    apply Fin.ext
    change lookupRowWire n bits i (1 + 1 * bits + bits + 3) = n + n * bits + bits + 3
    simp only [Nat.one_mul]
    rw [lookupRowWire, if_neg (by omega), if_neg (by omega)]
    omega
  have hBorrow : e (borrowWire 1 1 bits) = borrowWire n n bits := by
    apply Fin.ext
    change lookupRowWire n bits i (1 + 1 * bits + bits + 4) = n + n * bits + bits + 4
    simp only [Nat.one_mul]
    rw [lookupRowWire, if_neg (by omega), if_neg (by omega)]
    omega
  have hCarry (j : Fin (bits + 2)) : e (carryWire 1 1 bits j) = carryWire n n bits j := by
    apply Fin.ext
    change lookupRowWire n bits i (1 + 1 * bits + 1 + j.val) = n + n * bits + 1 + j.val
    simp only [Nat.one_mul]
    rw [lookupRowWire, if_neg (by omega), if_neg (by omega)]
    omega
  have h := NativeLiteralMatch.matchedCircuit_embed_x e
    (instantiate (n := 1) (slots := 1) ⟨0, code, .x 0⟩)
    (instantiate ⟨i, code, .x i⟩) (dataWire 1 1 bits 0) rfl
    (by change Instr.x (dataWire n n bits i) = .x (e (dataWire 1 1 bits 0)); rw [hData])
    (by simp [instantiate, layout, pattern, List.map_ofFn, Function.comp_def, hRecord])
    hSelect.symm hZero.symm hBorrow.symm
    (by
      intro j k hjk
      change carryWire n n bits (Fin.cast (patternLength ⟨i, code, .x i⟩) k) =
        e (carryWire 1 1 bits (Fin.cast (patternLength (n := 1) (slots := 1) ⟨0, code, .x 0⟩) j))
      rw [hCarry]
      exact congrArg (carryWire n n bits) (Fin.ext hjk.symm))
  simpa only [lookupRowTemplate, circuit, List.map_cons, List.map_nil, NativeLiteralMatch.tableCircuit,
    List.flatMap_cons, List.flatMap_nil, List.append_nil] using h

/-- The native word described by the program registers, viewed in the original data space. -/
def decodedWord {n slots bits : ℕ} (table : List (Row n slots bits)) (code : Fin slots → Fin bits → Bool) :
    List (Instr n) :=
  table.filterMap fun row => if code row.slot = row.code then some row.gate else none

private theorem selectedWord {n slots bits : ℕ} (table : List (Row n slots bits)) (x : Qubits (width n slots bits)) :
    NativeLiteralMatch.selectedGates (table.map instantiate) x =
      (decodedWord table (readRecord (n := n) x)).map (Steane.embedInstr (dataWire n slots bits)) := by
  rw [NativeLiteralMatch.selectedGates, decodedWord, List.filterMap_map, List.map_filterMap]
  apply List.filterMap_congr
  intro row hrow
  have h := matches_iff row x
  by_cases he : readRecord (n := n) x row.slot = row.code
  · simp [instantiate, he, h.mpr he]
  · have hf : NativeLiteralMatch.patternMatches (layout row) x = false :=
      Bool.eq_false_iff.mpr (fun hTrue => he (h.mp hTrue))
    simp [instantiate, he, hf]

/-- On each clean program-register fiber, the fixed circuit executes exactly the
decoded native word, preserving the program and all non-data wires. -/
theorem run_circuit {n slots bits : ℕ} (table : List (Row n slots bits)) (ψ : QState (width n slots bits))
    (hψ : ∀ x, dirty (n := n) (slots := slots) (bits := bits) x → ψ x = 0)
    (x : Qubits (width n slots bits)) (hx : ¬dirty (n := n) (slots := slots) (bits := bits) x) :
    runLayered (circuit table) ψ x =
      runLayer (decodedWord table (readRecord (n := n) x))
        (fun y => ψ (Steane.replaceBits (dataWire n slots bits) x y)) (x ∘ dataWire n slots bits) := by
  have hSpace : ∀ a ∈ table.map instantiate, ∀ y, dirty (n := n) (slots := slots) (bits := bits) y ↔
      NativeLiteralMatch.dirty a.layout y ∨ y a.layout.target = true := by
    intro a ha y
    obtain ⟨row, _, rfl⟩ := List.mem_map.mp ha
    exact sameWorkspace row y
  have hData : ∀ a ∈ table.map instantiate, ∀ b ∈ table.map instantiate, ∀ t ∈ a.layout.pattern,
      t.1 ∉ b.gate.support := by
    intro a ha b hb t ht
    obtain ⟨rowA, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨rowB, _, rfl⟩ := List.mem_map.mp hb
    exact allDataFree rowA rowB t ht
  rw [circuit, NativeLiteralMatch.run_tableCircuit _ _ hSpace hData ψ hψ x hx, selectedWord]
  have h := Steane.runEmbedded_apply (dataWire n slots bits) [decodedWord table (readRecord (n := n) x)] ψ x
  simpa [Steane.embedCircuit, runLayered] using h

theorem circuit_clean {n slots bits : ℕ} (table : List (Row n slots bits)) (ψ : QState (width n slots bits))
    (hψ : ∀ x, dirty (n := n) (slots := slots) (bits := bits) x → ψ x = 0)
    (x : Qubits (width n slots bits)) (hx : dirty (n := n) (slots := slots) (bits := bits) x) :
    runLayered (circuit table) ψ x = 0 := by
  apply NativeLiteralMatch.tableCircuit_clean _ _ _ ψ hψ x hx
  intro a ha y
  obtain ⟨row, _, rfl⟩ := List.mem_map.mp ha
  exact sameWorkspace row y

theorem circuit_valid {n slots bits : ℕ} (table : List (Row n slots bits)) :
    ∀ l ∈ circuit table, LayerOk l := NativeLiteralMatch.tableCircuit_valid _

theorem circuit_numInstr_le {n slots bits : ℕ} (table : List (Row n slots bits)) :
    numInstr (circuit table) ≤ table.length * (2 * (2 + 35 * (126 * (bits + 1) + 92)) + 75) := by
  have hLen : ∀ g ∈ table.map instantiate, g.layout.pattern.length ≤ bits := by
    intro g hg
    obtain ⟨row, _, rfl⟩ := List.mem_map.mp hg
    simp [instantiate, layout, pattern]
  simpa only [circuit, List.length_map] using
    NativeLiteralMatch.tableCircuit_numInstr_le (table.map instantiate) bits hLen

end QSampVerif.NativeProgramInterpreter
