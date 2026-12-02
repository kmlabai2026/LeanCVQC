import Theorems.Lem_QSampVerif_NativeProgrammableReadout

set_option autoImplicit false

namespace QSampVerif.NativeProgramCode

open QAlgorithms QAlgorithms.Complexity
open NativeProgrammableReadout (address address_injective)

def opcode {n : ℕ} : Instr n → Fin 5
  | .h _ => 0
  | .s _ => 1
  | .t _ => 2
  | .x _ => 3
  | .cnot _ _ _ => 4

def firstWire {n : ℕ} : Instr n → Fin n
  | .h i | .s i | .t i | .x i | .cnot i _ _ => i

def secondWire {n : ℕ} : Instr n → Option (Fin n)
  | .cnot _ j _ => some j
  | _ => none

private def signature {n : ℕ} (g : Instr n) : Fin 5 × Fin n × Option (Fin n) :=
  (opcode g, firstWire g, secondWire g)

private theorem signature_injective (n : ℕ) : Function.Injective (@signature n) := by
  intro g h he
  have hOp := congrArg Prod.fst he
  have hFirst := congrArg (fun x => x.2.1) he
  have hSecond := congrArg (fun x => x.2.2) he
  cases g <;> cases h <;> simp_all [signature, opcode, firstWire, secondWire]

/-- Fixed unary-sized record width. Opcode and operands use separate one-hot fields. -/
abbrev recordWidth (n : ℕ) := 5 + (n + n)

/-- An absent instruction is encoded by the all-zero record. -/
def record {n : ℕ} : Option (Instr n) → Fin (recordWidth n) → Bool
  | none => fun _ => false
  | some g => Fin.addCases (address (some (opcode g)))
      (Fin.addCases (address (some (firstWire g))) (address (secondWire g)))

private theorem record_injective (n : ℕ) : Function.Injective (@record n) := by
  have hSome (g : Instr n) : record (some g) ≠ record none := by
    intro he
    have hBit := congrFun he (Fin.castAdd (n + n) (opcode g))
    simp [record, address] at hBit
  intro g h he
  cases g with
  | none =>
    cases h with
    | none => rfl
    | some h => exact (hSome h he.symm).elim
  | some g =>
    cases h with
    | none => exact (hSome g he).elim
    | some h =>
      have hOp : address (some (opcode g)) = address (some (opcode h)) := by
        funext i
        simpa only [record, Fin.addCases_left] using congrFun he (Fin.castAdd (n + n) i)
      have hFirst : address (some (firstWire g)) = address (some (firstWire h)) := by
        funext i
        simpa only [record, Fin.addCases_right, Fin.addCases_left] using
          congrFun he (Fin.natAdd 5 (Fin.castAdd n i))
      have hSecond : address (secondWire g) = address (secondWire h) := by
        funext i
        simpa only [record, Fin.addCases_right] using congrFun he (Fin.natAdd 5 (Fin.natAdd n i))
      apply congrArg some
      apply signature_injective n
      exact Prod.ext (Option.some.inj (address_injective _ hOp))
        (Prod.ext (Option.some.inj (address_injective _ hFirst)) (address_injective _ hSecond))

private def cnotCandidate {n : ℕ} (i j : Fin n) : Option (Instr n) :=
  if h : i ≠ j then some (.cnot i j h) else none

private def localCandidates {n : ℕ} (i : Fin n) : List (Instr n) :=
  [.h i, .s i, .t i, .x i] ++ (List.finRange n).filterMap (cnotCandidate i)

/-- Enumerate the gate choices in wire order, with fixed opcode order on each wire. -/
private def candidates (n : ℕ) : List (Instr n) :=
  (List.finRange n).flatMap localCandidates

private theorem cnot_key {n : ℕ} {i j : Fin n} {g : Instr n} (h : cnotCandidate i j = some g) :
    firstWire g = i ∧ secondWire g = some j := by
  unfold cnotCandidate at h
  split at h
  · cases h
    exact ⟨rfl, rfl⟩
  · cases h

private theorem local_first {n : ℕ} {i : Fin n} {g : Instr n} (hg : g ∈ localCandidates i) :
    firstWire g = i := by
  rcases List.mem_append.mp hg with hHead | hCnot
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hHead
    rcases hHead with rfl | rfl | rfl | rfl <;> rfl
  · obtain ⟨j, _, hJ⟩ := List.mem_filterMap.mp hCnot
    exact (cnot_key hJ).1

private theorem local_nodup {n : ℕ} (i : Fin n) : (localCandidates i).Nodup := by
  unfold localCandidates
  rw [List.nodup_append]
  refine ⟨by simp, (List.nodup_finRange n).filterMap ?_, ?_⟩
  · intro j k g hj hk
    exact Option.some.inj ((cnot_key (Option.mem_def.mp hj)).2.symm.trans (cnot_key (Option.mem_def.mp hk)).2)
  · intro a ha b hb hab
    subst b
    obtain ⟨j, _, hJ⟩ := List.mem_filterMap.mp hb
    have hSecond := (cnot_key hJ).2
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> cases hSecond

private theorem candidate_nodup (n : ℕ) : (candidates n).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => local_nodup i, ?_⟩
  apply (List.nodup_finRange n).imp
  intro i j hij
  exact fun g hi hj => hij ((local_first hi).symm.trans (local_first hj))

private theorem candidate_mem {n : ℕ} (g : Instr n) : g ∈ candidates n := by
  apply List.mem_flatMap.mpr
  refine ⟨firstWire g, List.mem_finRange _, ?_⟩
  cases g with
  | h i | s i | t i | x i => simp [localCandidates, firstWire]
  | cnot i j h =>
    refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨j, List.mem_finRange j, ?_⟩)
    simp [cnotCandidate, firstWire, h]

private theorem candidate_count (n : ℕ) : (candidates n).length ≤ 5 * n * (n + 1) := by
  have localLen (i : Fin n) : (localCandidates i).length ≤ 4 + n := by
    unfold localCandidates
    rw [List.length_append]
    exact Nat.add_le_add_left ((List.length_filterMap_le _ _).trans_eq List.length_finRange) _
  have hBound (xs : List (Fin n)) : (xs.flatMap localCandidates).length ≤ xs.length * (4 + n) := by
    induction xs with
    | nil => simp
    | cons i is ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      exact (Nat.add_le_add (localLen i) ih).trans_eq (Nat.add_comm _ _)
  have h := hBound (List.finRange n)
  rw [List.length_finRange] at h
  exact h.trans (by rw [Nat.mul_comm 5 n, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega))

/-- A single instruction slot in the padded native program. -/
def slotCode {n : ℕ} (word : List (Instr n)) (slots : ℕ) (s : Fin slots) : Fin (recordWidth n) → Bool :=
  record word[s.val]?

private def row {n slots : ℕ} (s : Fin slots) (g : Instr n) :
    NativeProgramInterpreter.Row n slots (recordWidth n) :=
  ⟨s, record (some g), g⟩

private def table (n slots : ℕ) : List (NativeProgramInterpreter.Row n slots (recordWidth n)) :=
  (List.finRange slots).flatMap (fun s => (candidates n).map (row s))

abbrev width (n slots : ℕ) := NativeProgramInterpreter.width n slots (recordWidth n)

/-- The same circuit executes every bounded native program whose records are
placed into the slot registers. -/
def circuit (n slots : ℕ) : Layered (width n slots) :=
  NativeProgramInterpreter.circuit (table n slots)

private theorem filterMap_code {α : Type} [DecidableEq α] (xs : List α) (g : α) :
    xs.filterMap (fun a => if g = a then some a else none) = xs.filter (· = g) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    by_cases h : g = a
    · subst a
      simp [ih]
    · simp [h, Ne.symm h, ih]

private theorem decode_slot {n slots : ℕ} (code : Fin slots → Option (Instr n)) (s : Fin slots) :
    ((candidates n).map (row s)).filterMap
      (fun r => if record (code r.slot) = r.code then some r.gate else none) = (code s).toList := by
  classical
  rw [List.filterMap_map]
  have h : ((candidates n).filterMap (fun g => if record (code s) = record (some g) then some g else none)) =
      ((candidates n).filterMap (fun g => if code s = some g then some g else none)) := by
    apply List.filterMap_congr
    intro g _
    simp only [(record_injective n).eq_iff]
  change ((candidates n).filterMap (fun g => if record (code s) = record (some g) then some g else none)) = _
  rw [h]
  cases he : code s with
  | none => simp
  | some g =>
    simp only [Option.some.injEq, Option.toList_some]
    rw [filterMap_code, List.filter_eq, List.count_eq_one_of_mem (candidate_nodup n) (candidate_mem g)]
    rfl

private theorem decode_table {n slots : ℕ} (code : Fin slots → Option (Instr n)) :
    NativeProgramInterpreter.decodedWord (table n slots) (record ∘ code) = (List.finRange slots).filterMap code := by
  unfold NativeProgramInterpreter.decodedWord table
  rw [List.filterMap_flatMap]
  have h : ((List.finRange slots).flatMap fun s => ((candidates n).map (row s)).filterMap
        (fun r => if (record ∘ code) r.slot = r.code then some r.gate else none)) =
      (List.finRange slots).flatMap fun s => (code s).toList :=
    List.flatMap_congr (fun s _ => decode_slot code s)
  rw [h]
  have hList (xs : List (Fin slots)) : (xs.flatMap (fun s => (code s).toList)) = xs.filterMap code := by
    induction xs with
    | nil => rfl
    | cons s ss ih =>
      simp only [List.flatMap_cons, List.filterMap_cons, ih]
      cases code s <;> rfl
  exact hList _

private theorem filter_slots {α : Type} (word : List α) (slots : ℕ) :
    ((List.finRange slots).filterMap fun s => word[s.val]?) = word.take slots := by
  induction slots generalizing word with
  | zero => rfl
  | succ slots ih =>
    cases word with
    | nil => simp
    | cons g gs => simp [List.finRange_succ, List.filterMap_map, ih]

/-- Any bounded native gate word is executed on the data fiber specified by the
padded program records; zero padding has no effect. -/
theorem run_word {n slots : ℕ} (word : List (Instr n)) (hLen : word.length ≤ slots)
    (ψ : QState (width n slots))
    (hψ : ∀ x, NativeProgramInterpreter.dirty (n := n) (slots := slots) (bits := recordWidth n) x → ψ x = 0)
    (x : Qubits (width n slots))
    (hx : ¬NativeProgramInterpreter.dirty (n := n) (slots := slots) (bits := recordWidth n) x)
    (hCode : ∀ s, NativeProgramInterpreter.readRecord (n := n) x s = slotCode word slots s) :
    runLayered (circuit n slots) ψ x =
      runLayer word (fun y => ψ (Steane.replaceBits (NativeProgramInterpreter.dataWire n slots (recordWidth n)) x y))
        (x ∘ NativeProgramInterpreter.dataWire n slots (recordWidth n)) := by
  rw [circuit, NativeProgramInterpreter.run_circuit _ ψ hψ x hx]
  have hProgram : NativeProgramInterpreter.readRecord (n := n) x = record ∘ (fun s : Fin slots => word[s.val]?) :=
    funext hCode
  rw [hProgram, decode_table, filter_slots, List.take_of_length_le hLen]

theorem circuit_valid (n slots : ℕ) : ∀ l ∈ circuit n slots, LayerOk l :=
  NativeProgramInterpreter.circuit_valid _

theorem circuit_numInstr_le (n slots : ℕ) :
    numInstr (circuit n slots) ≤ (slots * (5 * n * (n + 1))) *
      (2 * (2 + 35 * (126 * (recordWidth n + 1) + 92)) + 75) := by
  have ht (l : List (Fin slots)) : (l.flatMap fun s => (candidates n).map (row s)).length =
      l.length * (candidates n).length := by
    induction l with
    | nil => simp
    | cons s ss ih => simp [ih, Nat.add_mul, Nat.add_comm]
  have hLen : (table n slots).length ≤ slots * (5 * n * (n + 1)) := by
    unfold table
    rw [ht, List.length_finRange]
    exact Nat.mul_le_mul_left _ (candidate_count n)
  exact (NativeProgramInterpreter.circuit_numInstr_le (table n slots)).trans (Nat.mul_le_mul_right _ hLen)

end QSampVerif.NativeProgramCode
