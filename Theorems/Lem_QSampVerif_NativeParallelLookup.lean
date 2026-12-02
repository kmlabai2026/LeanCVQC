import Theorems.Lem_QSampVerif_NativeProgramInterpreter

set_option autoImplicit false

namespace QSampVerif.NativeParallelLookup

open QAlgorithms QAlgorithms.Complexity
open NativeProgramInterpreter (Row width readRecord dataWire)

private def bitWords : (bits : ℕ) → List (Fin bits → Bool)
  | 0 => [Fin.elim0]
  | bits + 1 => (bitWords bits).map (Fin.cons false) ++ (bitWords bits).map (Fin.cons true)

private theorem bitWords_nodup (bits : ℕ) : (bitWords bits).Nodup := by
  induction bits with
  | zero => simp [bitWords]
  | succ bits ih =>
    have hCons (b : Bool) : Function.Injective (Fin.cons (α := fun _ : Fin (bits + 1) => Bool) b) := by
      intro v w h
      simpa using congrArg (fun f : Fin (bits + 1) → Bool => Fin.tail f) h
    simp only [bitWords, List.nodup_append]
    refine ⟨ih.map (hCons false), ih.map (hCons true), ?_⟩
    intro u hu v hv h
    obtain ⟨u', _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨v', _, rfl⟩ := List.mem_map.mp hv
    have he : false = true := by simpa using congrFun h 0
    contradiction

private theorem bitWords_mem {bits : ℕ} (w : Fin bits → Bool) : w ∈ bitWords bits := by
  induction bits with
  | zero =>
    have h : w = Fin.elim0 := funext fun i => i.elim0
    simp [bitWords, h]
  | succ bits ih =>
    have hTail := ih (Fin.tail w)
    simp only [bitWords, List.mem_append]
    cases hb : w 0
    · exact .inl (List.mem_map.mpr ⟨Fin.tail w, hTail, by simpa only [hb] using Fin.cons_self_tail w⟩)
    · exact .inr (List.mem_map.mpr ⟨Fin.tail w, hTail, by simpa only [hb] using Fin.cons_self_tail w⟩)

private theorem bitWords_length (bits : ℕ) : (bitWords bits).length = 2 ^ bits := by
  induction bits with
  | zero => rfl
  | succ bits ih => simp only [bitWords, List.length_append, List.length_map, ih, pow_succ, Nat.mul_two]

private theorem single_match {A B : Type} [DecidableEq A] (values : List A) (hNo : values.Nodup)
    (x : A) (hx : x ∈ values) (lookup : A → Bool) (b : B) :
    values.filterMap (fun y => if lookup y then if x = y then some b else none else none) =
      if lookup x then [b] else [] := by
  induction values with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.nodup_cons.mp hNo with ⟨hNotMem, hTail⟩
    by_cases he : x = y
    · subst y
      have hNone : ys.filterMap (fun y => if lookup y then if x = y then some b else none else none) = [] := by
        apply List.filterMap_eq_nil_iff.mpr
        intro y hy
        have hNe : x ≠ y := fun h => hNotMem (h.symm ▸ hy)
        cases lookup y <;> simp [hNe]
      cases eq : lookup x <;> simp [eq, hNone]
    · have hx' : x ∈ ys := (List.mem_cons.mp hx).resolve_left he
      rw [List.filterMap_cons, ih hTail hx']
      cases lookup y <;> simp [he]

private def row {n bits : ℕ} (i : Fin n) (s : Fin bits → Bool) : Row n n bits :=
  ⟨i, s, .x i⟩

private def activeRows {n bits : ℕ} (f : Fin n → (Fin bits → Bool) → Bool) (i : Fin n) :
    List (Row n n bits) :=
  (bitWords bits).filterMap fun s => if f i s then some (row i s) else none

private def table {n bits : ℕ} (f : Fin n → (Fin bits → Bool) → Bool) :
    List (Row n n bits) :=
  (List.finRange n).flatMap (activeRows f)

private def selected {n bits : ℕ} (f : Fin n → (Fin bits → Bool) → Bool) (program : Fin n → Fin bits → Bool) :
    List (Fin n) :=
  (List.finRange n).filter fun i => f i (program i)

private theorem activeRows_decode {n bits : ℕ} (f : Fin n → (Fin bits → Bool) → Bool)
    (program : Fin n → Fin bits → Bool) (i : Fin n) :
    NativeProgramInterpreter.decodedWord (activeRows f i) program =
      if f i (program i) then [Instr.x i] else [] := by
  unfold NativeProgramInterpreter.decodedWord activeRows
  rw [List.filterMap_filterMap]
  convert single_match (bitWords bits) (bitWords_nodup bits) (program i)
    (bitWords_mem (program i)) (f i) (Instr.x i) using 1
  apply List.filterMap_congr
  intro s _
  cases f i s <;> simp [row]

private theorem table_decode {n bits : ℕ} (f : Fin n → (Fin bits → Bool) → Bool)
    (program : Fin n → Fin bits → Bool) :
    NativeProgramInterpreter.decodedWord (table f) program = (selected f program).map Instr.x := by
  have hSplit (xs : List (Fin n)) :
      (xs.flatMap (fun i => if f i (program i) then [Instr.x i] else [])) =
        (xs.filter fun i => f i (program i)).map Instr.x := by
    induction xs with
    | nil => rfl
    | cons i xs ih => cases h : f i (program i) <;> simp [h, ih]
  unfold table selected
  change ((List.finRange n).flatMap (activeRows f)).filterMap _ = _
  rw [List.filterMap_flatMap, ← hSplit]
  exact List.flatMap_congr (fun i _ => activeRows_decode f program i)

private theorem x_eval {n : ℕ} (i : Fin n) (ψ : QState n) (x : Qubits n) :
    (Instr.x i).apply ψ x = ψ (Function.update x i (! x i)) := by
  cases hi : x i <;> simp [Instr.apply, apply1, xMat, hi]

private theorem xWord_eval {n : ℕ} (targets : List (Fin n)) (hNo : targets.Nodup) (ψ : QState n)
    (x : Qubits n) :
    runLayer (targets.map Instr.x) ψ x = ψ (fun i => xor (x i) (decide (i ∈ targets))) := by
  induction targets generalizing ψ with
  | nil => simp [runLayer]
  | cons j js ih =>
    rcases List.nodup_cons.mp hNo with ⟨hNotMem, hTail⟩
    change runLayer (js.map Instr.x) ((Instr.x j).apply ψ) x = _
    rw [ih hTail, x_eval]
    congr 1
    funext i
    by_cases he : i = j
    · subst i
      cases x j <;> simp [hNotMem]
    · simp [List.mem_cons, he]

/-- Run a fixed Boolean lookup on each equally wide input slot and toggle one
output bit per slot. The lookup functions are fixed when constructing the circuit. -/
def circuit {n bits : ℕ} (f : Fin n → (Fin bits → Bool) → Bool) :
    Layered (width n n bits) :=
  NativeProgramInterpreter.circuit (table f)

/-- The fixed input patterns on which a Boolean lookup toggles its output. -/
def lookupCodes {bits : ℕ} (f : (Fin bits → Bool) → Bool) : List (Fin bits → Bool) :=
  (bitWords bits).filter f

/-- Decompose each parallel slot into relocations of one-slot templates. -/
theorem circuit_eq_templates {n bits : ℕ} (f : Fin n → (Fin bits → Bool) → Bool) :
    circuit f = (List.finRange n).flatMap (fun i =>
      (lookupCodes (f i)).flatMap (fun code =>
        Steane.embedCircuit (NativeProgramInterpreter.lookupRowEmbedding n bits i) (NativeProgramInterpreter.lookupRowTemplate code))) := by
  rw [circuit, NativeProgramInterpreter.circuit_eq_rows, table, List.flatMap_assoc]
  apply List.flatMap_congr
  intro i _
  have hActive : activeRows f i = (lookupCodes (f i)).map (row i) := by
    unfold activeRows lookupCodes
    induction bitWords bits with
    | nil => rfl
    | cons code codes ih => cases hf : f i code <;> simp [hf, ih]
  rw [hActive, List.flatMap_map]
  exact List.flatMap_congr (fun code _ => NativeProgramInterpreter.lookupRow_eq_template i code)

/-- Lookup is an exact reversible update on each basis fiber and also applies
to arbitrary complex superpositions of input records. -/
theorem run_circuit {n bits : ℕ} (f : Fin n → (Fin bits → Bool) → Bool)
    (ψ : QState (width n n bits))
    (hψ : ∀ x, NativeProgramInterpreter.dirty (n := n) (slots := n) (bits := bits) x → ψ x = 0)
    (x : Qubits (width n n bits))
    (hx : ¬NativeProgramInterpreter.dirty (n := n) (slots := n) (bits := bits) x) :
    runLayered (circuit f) ψ x = ψ (Steane.replaceBits (dataWire n n bits) x
      (fun i => xor (x (dataWire n n bits i)) (f i (readRecord (n := n) x i)))) := by
  have hNo : (selected f (readRecord (n := n) x)).Nodup := (List.nodup_finRange n).filter _
  rw [circuit, NativeProgramInterpreter.run_circuit (table f) ψ hψ x hx, table_decode, xWord_eval _ hNo]
  simp [selected]

theorem circuit_clean {n bits : ℕ} (f : Fin n → (Fin bits → Bool) → Bool)
    (ψ : QState (width n n bits))
    (hψ : ∀ x, NativeProgramInterpreter.dirty (n := n) (slots := n) (bits := bits) x → ψ x = 0)
    (x : Qubits (width n n bits))
    (hx : NativeProgramInterpreter.dirty (n := n) (slots := n) (bits := bits) x) :
    runLayered (circuit f) ψ x = 0 := NativeProgramInterpreter.circuit_clean _ ψ hψ x hx

theorem circuit_valid {n bits : ℕ} (f : Fin n → (Fin bits → Bool) → Bool) :
    ∀ l ∈ circuit f, LayerOk l := NativeProgramInterpreter.circuit_valid _

private theorem table_length_le {n bits : ℕ} (f : Fin n → (Fin bits → Bool) → Bool) :
    (table f).length ≤ n * 2 ^ bits := by
  have hLen (word : List (Fin n)) : (word.flatMap (activeRows f)).length ≤ word.length * 2 ^ bits := by
    induction word with
    | nil => simp
    | cons i is ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hHead : (activeRows f i).length ≤ 2 ^ bits :=
        (List.length_filterMap_le _ _).trans (bitWords_length bits).le
      omega
  simpa only [table, List.length_finRange] using hLen (List.finRange n)

/-- For fixed lookup arity, the actual native circuit uses linearly many gates
in the number of lookup operations. -/
theorem circuit_numInstr_le {n bits : ℕ} (f : Fin n → (Fin bits → Bool) → Bool) :
    numInstr (circuit f) ≤ n * 2 ^ bits * (2 * (2 + 35 * (126 * (bits + 1) + 92)) + 75) :=
  (NativeProgramInterpreter.circuit_numInstr_le (table f)).trans
    (Nat.mul_le_mul_right _ (table_length_le f))

end QSampVerif.NativeParallelLookup
