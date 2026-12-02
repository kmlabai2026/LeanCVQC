import Definitions.QSampVerif_SteaneEncoder

/-!
# Executable serialization of the Steane encoder

The serializer traverses the seven-way concatenation tree in preorder.
Each node writes the base gates at its seven block input indices. The
index formula allows the traversal to use ordinary natural numbers. The
serialization theorem checks the result against the published wire,
layer, and tuple encodings.
-/

set_option autoImplicit false

namespace QSampVerif.Steane

open QAlgorithms QAlgorithms.Complexity

private lemma blockWire_index (v : ℕ) (i : Fin 7) (j : Fin (7 ^ v)) :
    (blockWire v i j).val = i.val * 7 ^ v + j.val := by
  change j.val + 7 ^ v * i.val = _
  rw [Nat.mul_comm, Nat.add_comm]

/-- The input wire in a block of `7^v` wires has index `(7^v - 1) / 3`. -/
lemma encoderInput_index (v : ℕ) : (encoderInput v).val = (7 ^ v - 1) / 3 := by
  have h : ∀ v, 3 * (encoderInput v).val + 1 = 7 ^ v := by
    intro v
    induction v with
    | zero => decide
    | succ v ih =>
      cases v with
      | zero => decide
      | succ v =>
        rw [encoderInput, blockWire_index]
        change 3 * (2 * 7 ^ (v + 1) + (encoderInput (v + 1)).val) + 1 = 7 ^ (v + 1 + 1)
        rw [pow_succ 7 (v + 1)]
        omega
  have hv := h v
  omega

private def emitInstr {n : ℕ} (wire : Fin n → ℕ) : Instr n → Str
  | .h i => encNat 0 ++ encNat (wire i)
  | .s i => encNat 1 ++ encNat (wire i)
  | .t i => encNat 2 ++ encNat (wire i)
  | .x i => encNat 3 ++ encNat (wire i)
  | .cnot i j _ => encNat 4 ++ encNat (wire i) ++ encNat (wire j)

private def emitLayer {n : ℕ} (wire : Fin n → ℕ) (l : List (Instr n)) : Str :=
  encStr (l.map (emitInstr wire))

private def emitBody {n : ℕ} (wire : Fin n → ℕ) (c : Layered n) : Str :=
  c.flatMap (emitLayer wire)

private lemma emitInstr_embed {n m : ℕ} (wire : Fin m → ℕ) (e : Fin n ↪ Fin m) (g : Instr n) :
    emitInstr wire (embedInstr e g) = emitInstr (wire ∘ e) g := by
  cases g <;> rfl

private lemma emitLayer_embed {n m : ℕ} (wire : Fin m → ℕ) (e : Fin n ↪ Fin m)
    (l : List (Instr n)) : emitLayer wire (l.map (embedInstr e)) = emitLayer (wire ∘ e) l := by
  simp [emitLayer, List.map_map, Function.comp_def, emitInstr_embed]

private lemma emitBody_embed {n m : ℕ} (wire : Fin m → ℕ) (e : Fin n ↪ Fin m) (c : Layered n) :
    emitBody wire (embedCircuit e c) = emitBody (wire ∘ e) c := by
  simp [emitBody, embedCircuit, List.flatMap_map, Function.comp_def, emitLayer_embed]

private lemma emitBody_append {n : ℕ} (wire : Fin n → ℕ) (c d : Layered n) :
    emitBody wire (c ++ d) = emitBody wire c ++ emitBody wire d := List.flatMap_append

private lemma emitBody_flatten {n : ℕ} (wire : Fin n → ℕ) (cs : List (Layered n)) :
    emitBody wire cs.flatten = (cs.map (emitBody wire)).flatten := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.flatten_cons, emitBody_append, ih, List.map_cons]

/-- Serialize the layers of one block in preorder. Its width is `7^v` and its first wire has
index `offset`. The output contains the layer bodies and leaves the layer count to the caller. -/
def compileBody : ℕ → ℕ → Str
  | 0, _ => []
  | v + 1, offset =>
      let stride := 7 ^ v
      let shift := (stride - 1) / 3
      emitBody (fun i => offset + i.val * stride + shift) baseEncoder ++
        (List.ofFn fun i : Fin 7 => compileBody v (offset + i.val * stride)).flatten

private lemma compileBody_emit (v offset : ℕ) :
    compileBody v offset = emitBody (fun i => offset + i.val) (encoder v) := by
  induction v generalizing offset with
  | zero => rfl
  | succ v ih =>
    cases v with
    | zero =>
      simp [compileBody, encoder, emitBody]
    | succ v =>
      have hWire (i : Fin 7) : (outerWires (v + 1) i).val =
          i.val * 7 ^ (v + 1) + (7 ^ (v + 1) - 1) / 3 := by
        change (blockWire (v + 1) i (encoderInput (v + 1))).val = _
        rw [blockWire_index, encoderInput_index]
      rw [compileBody, encoder]
      simp only [emitBody_append, emitBody_flatten, emitBody_embed, List.map_ofFn,
        Function.comp_def, blockWire_index, hWire, ih, Nat.add_assoc]

private lemma baseEncoder_length : baseEncoder.length = 18 := by decide

/-- Every internal node contributes eighteen singleton layers, for `3 * (7^v - 1)` layers. -/
lemma encoder_length (v : ℕ) : (encoder v).length = 3 * (7 ^ v - 1) := by
  have h : ∀ v, (encoder v).length + 3 = 3 * 7 ^ v := by
    intro v
    induction v with
    | zero => decide
    | succ v ih =>
      cases v with
      | zero => decide
      | succ v =>
        simp only [encoder, List.length_append, embedCircuit, List.length_map, baseEncoder_length,
          List.length_flatten, List.map_ofFn, Function.comp_def, List.ofFn_const, List.sum_replicate]
        rw [pow_succ 7 (v + 1)]
        simp only [nsmul_eq_mul]
        omega
  have hv := h v
  omega

/-- The executable serializer determines the number of seven-qubit concatenations from the
input length and writes the two fields expected by the published circuit syntax. -/
def compileEncoder (s : Str) : Str :=
  let v := Nat.log 7 s.length
  let n := 7 ^ v
  tup [unary ((n - 1) / 3), encNat (3 * (n - 1)) ++ compileBody v 0]

/-- On the advertised unary input, the serializer produces exactly the published circuit code. -/
lemma compileEncoder_correct (v : ℕ) :
    compileEncoder (unary (7 ^ v)) = tup [unary (encoderInput v).val, encCirc (encoder v)] := by
  simp only [compileEncoder, unary, List.length_replicate, Nat.log_pow (by decide : 1 < 7),
    encoderInput_index, compileBody_emit, zero_add, encCirc, encStr, List.length_map, encoder_length]
  rfl

private lemma encInstr_length {n : ℕ} (g : Instr n) : (encInstr g).length ≤ 2 * n + 7 := by
  cases g with
  | h i | s i | t i | x i =>
    have hi := i.isLt
    simp [encInstr, encNat]; omega
  | cnot i j _ =>
    have hi := i.isLt
    have hj := j.isLt
    simp [encInstr, encNat]; omega

private lemma flatMap_length_bound {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (h : ∀ x ∈ l, (f x).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    have hl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

private lemma encLayer_length {n : ℕ} (l : List (Instr n)) :
    (encLayer l).length ≤ 1 + (2 * n + 8) * l.length := by
  have h := flatMap_length_bound l encInstr (2 * n + 7) (fun g _ => encInstr_length g)
  simp only [encLayer, encStr, encNat, List.length_map, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  change (l.length + 1) + (l.flatMap encInstr).length ≤ _
  rw [show (2 * n + 8) * l.length = l.length * (2 * n + 7) + l.length by ring]
  omega

private lemma encCirc_length {n : ℕ} (c : Layered n) :
    (encCirc c).length ≤ 1 + 2 * c.length + (2 * n + 8) * numInstr c := by
  have hBody : (c.flatMap encLayer).length ≤ c.length + (2 * n + 8) * numInstr c := by
    induction c with
    | nil => simp [numInstr]
    | cons l c ih =>
      have hl := encLayer_length l
      simp only [List.flatMap_cons, List.length_append, List.length_cons, numInstr, List.map_cons,
        List.sum_cons, Nat.mul_add] at *
      omega
  simp only [encCirc, encStr, encNat, List.length_map, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  change (c.length + 1) + (c.flatMap encLayer).length ≤ _
  omega

private lemma numInstr_append {n : ℕ} (c d : Layered n) :
    numInstr (c ++ d) = numInstr c + numInstr d := by simp [numInstr]

private lemma numInstr_embed {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) :
    numInstr (embedCircuit e c) = numInstr c := by
  simp [numInstr, embedCircuit, List.map_map, Function.comp_def]

private lemma numInstr_flatten {n : ℕ} (c : List (Layered n)) :
    numInstr c.flatten = (c.map numInstr).sum := by
  induction c with
  | nil => rfl
  | cons a c ih => simp [List.flatten_cons, numInstr_append, ih]

/-- The number of gates equals the number of layers because each layer has one gate. -/
lemma encoder_numInstr (v : ℕ) : numInstr (encoder v) = (encoder v).length := by
  induction v with
  | zero => decide
  | succ v ih =>
    cases v with
    | zero => decide
    | succ v =>
      have hb : numInstr baseEncoder = baseEncoder.length := by decide
      have hLen {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) :
          (embedCircuit e c).length = c.length := by simp [embedCircuit]
      rw [encoder]
      simp only [numInstr_append, numInstr_flatten, List.length_append, List.length_flatten,
        List.map_ofFn, Function.comp_def, numInstr_embed, ih, hb, hLen]

private lemma selfDelim_length (x : Str) : (selfDelim x).length = 2 * x.length + 1 := by
  have h : (x.flatMap (fun b => [true, b])).length = 2 * x.length := by
    induction x with
    | nil => rfl
    | cons b x ih => simp [ih, Nat.mul_succ]
  simp [selfDelim, h]

/-- Includes all layer headers, unary wire indices, and both self-delimiting fields. -/
lemma compileEncoder_length (s : Str) : (compileEncoder s).length ≤ 100 * (s.length + 1) ^ 2 := by
  let v := Nat.log 7 s.length
  let n := 7 ^ v
  let t := s.length + 1
  have hCompile : compileEncoder s = tup [unary (encoderInput v).val, encCirc (encoder v)] := by
    simp only [compileEncoder, v, encoderInput_index, compileBody_emit, zero_add, encCirc, encStr,
      List.length_map, encoder_length]
    rfl
  have ht : 1 ≤ t := by simp [t]
  have hn : n ≤ t := by
    by_cases h : s.length = 0
    · simp [n, v, t, h]
    · exact (Nat.pow_log_le_self 7 h).trans (by omega)
  have hWire : (encoderInput v).val ≤ t := (encoderInput v).isLt.le.trans hn
  have hLayers : (encoder v).length ≤ 3 * t := by
    rw [encoder_length]
    change 3 * (n - 1) ≤ 3 * t
    omega
  have hGate : (2 * n + 8) * numInstr (encoder v) ≤ (2 * t + 8) * (3 * t) := by
    rw [encoder_numInstr]
    exact Nat.mul_le_mul (by omega) hLayers
  have hc : (encCirc (encoder v)).length ≤ 1 + 2 * (encoder v).length +
      (2 * n + 8) * numInstr (encoder v) := encCirc_length _
  have hCode : (encCirc (encoder v)).length ≤ 1 + 6 * t + (2 * t + 8) * (3 * t) :=
    hc.trans (by omega)
  rw [hCompile]
  simp only [tup, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
    selfDelim_length, unary, List.length_replicate]
  change 2 * (encoderInput v).val + 1 + (2 * (encCirc (encoder v)).length + 1) ≤ 100 * t ^ 2
  have ht_sq : t ≤ t ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul_left t ht
  nlinarith

end QSampVerif.Steane
