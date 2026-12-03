import Theorems.Lem_QSampVerif_NativePacketResponse

set_option autoImplicit false

namespace QSampVerif.NativeGroupedOr

open QAlgorithms QAlgorithms.Complexity

/-- Reversible loading uses disjoint core, read-only input, and reusable scratch wires. -/
structure Layout (n core input : ℕ) where
  coreWire : Fin core ↪ Fin n
  inputWire : Fin input ↪ Fin n
  scratchWire : Fin (input + 4) ↪ Fin n
  input_ne_core : ∀ i j, inputWire i ≠ coreWire j
  input_ne_scratch : ∀ i j, inputWire i ≠ scratchWire j
  core_ne_scratch : ∀ i j, coreWire i ≠ scratchWire j

/-- The reversible loader is initialized with a zero scratch bank. -/
def Clean {n c k : ℕ} (L : Layout n c k) (ψ : QState n) : Prop :=
  ∀ x j, x (L.scratchWire j) = true → ψ x = 0

private def sources {c : ℕ} (w : List (Fin c)) (i : Fin c) : List (Fin w.length) :=
  (List.finRange w.length).filter fun j => decide (w.get j = i)

private theorem sources_length {c : ℕ} (w : List (Fin c)) (i : Fin c) :
    (sources w i).length ≤ w.length := by
  simpa [sources] using List.length_filter_le (fun j => decide (w.get j = i)) (List.finRange w.length)

private def groupPattern {n c : ℕ} {w : List (Fin c)}
    (L : Layout n c w.length) (i : Fin c) : List (Fin n × Bool) :=
  (sources w i).map fun j => (L.inputWire j, false)

private def groupLayout {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (i : Fin c) : NativeLiteralMatch.Layout n where
  pattern := groupPattern L i
  target := L.coreWire i
  zero := L.scratchWire ⟨w.length + 2, by omega⟩
  borrow := L.scratchWire ⟨w.length + 3, by omega⟩
  flags := (Fin.castLEEmb (show ((groupPattern L i ++ [(L.coreWire i, true)]).length + 1) ≤ w.length + 4 by
    have hl := sources_length w i
    simp [groupPattern]
    omega)).trans L.scratchWire
  zero_ne_borrow := by
    intro h
    have he := congrArg Fin.val (L.scratchWire.injective h)
    change w.length + 2 = w.length + 3 at he
    omega
  flags_ne_zero := by
    intro j h
    have he := congrArg Fin.val (L.scratchWire.injective h)
    change j.val = w.length + 2 at he
    have hj := j.isLt
    have hl := sources_length w i
    simp [groupPattern] at hj
    omega
  flags_ne_borrow := by
    intro j h
    have he := congrArg Fin.val (L.scratchWire.injective h)
    change j.val = w.length + 3 at he
    have hj := j.isLt
    have hl := sources_length w i
    simp [groupPattern] at hj
    omega
  data_ne_zero := by
    intro t ht
    simp only [List.mem_append, List.mem_singleton, groupPattern, List.mem_map] at ht
    obtain ⟨j, _, rfl⟩ | rfl := ht
    · exact L.input_ne_scratch j _
    · exact L.core_ne_scratch i _
  data_ne_borrow := by
    intro t ht
    simp only [List.mem_append, List.mem_singleton, groupPattern, List.mem_map] at ht
    obtain ⟨j, _, rfl⟩ | rfl := ht
    · exact L.input_ne_scratch j _
    · exact L.core_ne_scratch i _
  data_ne_flags := by
    intro t ht j
    simp only [List.mem_append, List.mem_singleton, groupPattern, List.mem_map] at ht
    obtain ⟨r, _, rfl⟩ | rfl := ht
    · exact L.input_ne_scratch r _
    · exact L.core_ne_scratch i _
  pattern_ne_target := by
    intro t ht
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    exact L.input_ne_core j i

/-- The OR of the source bits routed to one destination. -/
def groupBit {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length) (x : Qubits n)
    (i : Fin c) : Bool :=
  (List.finRange w.length).any fun j => decide (w.get j = i) && x (L.inputWire j)

private theorem groupMatches {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (x : Qubits n) (i : Fin c) :
    NativeLiteralMatch.patternMatches (groupLayout w L i) x = !(groupBit w L x i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [NativeLiteralMatch.patternMatches, groupLayout, groupPattern, List.all_map,
    List.all_eq_true, sources, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    Function.comp_apply, beq_iff_eq, Bool.not_eq_true', groupBit, List.any_eq_false,
    Bool.and_eq_true, true_implies]
  constructor
  · intro h j hj
    exact Bool.false_ne_true ((h j hj.1).symm.trans hj.2)
  · intro h j hj
    cases hx : x (L.inputWire j) with
    | false => rfl
    | true => exact (h j ⟨hj, hx⟩).elim

private theorem layered_append {n : ℕ} (a b : Layered n) (ψ : QState n) :
    runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append ..

private theorem numInstr_append {n : ℕ} (a b : Layered n) :
    numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]

private theorem apply_x {n : ℕ} (i : Fin n) (ψ : QState n) (x : Qubits n) :
    (Instr.x i).apply ψ x = ψ (Function.update x i (!x i)) := by
  cases hi : x i <;> simp [Instr.apply, apply1, xMat, hi]

/-- One OR-controlled flip, using X followed by a flip on the all-false pattern. -/
def groupCircuit {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (i : Fin c) : Layered n :=
  [[.x (L.coreWire i)]] ++ NativeLiteralMatch.circuit (groupLayout w L i)

/-- Executing one group updates only its destination and exactly realizes its OR, coherently. -/
theorem run_groupCircuit {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (i : Fin c) (ψ : QState n) (hClean : Clean L ψ) (x : Qubits n) :
    runLayered (groupCircuit w L i) ψ x =
      ψ (Function.update x (L.coreWire i) (xor (x (L.coreWire i)) (groupBit w L x i))) := by
  have hxclean : ∀ y, NativeLiteralMatch.dirty (groupLayout w L i) y →
      (Instr.x (L.coreWire i)).apply ψ y = 0 := by
    intro y hy
    rw [apply_x]
    obtain hz | ⟨j, hj⟩ := hy
    · apply hClean _ ⟨w.length + 2, by omega⟩
      rwa [Function.update_of_ne (L.core_ne_scratch i _).symm]
    · let s : Fin (w.length + 4) := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (by
        have hl := sources_length w i
        change (groupPattern L i ++ [(L.coreWire i, true)]).length + 1 ≤ _
        simp [groupPattern]
        omega)⟩
      apply hClean _ s
      rwa [Function.update_of_ne (L.core_ne_scratch i _).symm]
  rw [groupCircuit, layered_append]
  change runLayered (NativeLiteralMatch.circuit (groupLayout w L i))
    ((Instr.x (L.coreWire i)).apply ψ) x = _
  rw [NativeLiteralMatch.run_circuit _ _ hxclean, apply_x, groupMatches]
  let t := L.coreWire i
  let bit := groupBit w L x i
  change ψ (Function.update (Function.update x t (xor (x t) (!bit))) t
      (!(Function.update x t (xor (x t) (!bit)) t))) =
    ψ (Function.update x t (xor (x t) bit))
  rw [Function.update_self, Function.update_idem]
  congr 1
  cases x t <;> cases bit <;> rfl

theorem groupCircuit_clean {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (i : Fin c) (ψ : QState n) (hClean : Clean L ψ) :
    Clean L (runLayered (groupCircuit w L i) ψ) := by
  intro x j hj
  rw [run_groupCircuit w L i ψ hClean]
  apply hClean _ j
  rwa [Function.update_of_ne (L.core_ne_scratch i j).symm]

set_option maxHeartbeats 1000000 in
theorem groupCircuit_numInstr_le {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (i : Fin c) :
    numInstr (groupCircuit w L i) ≤ 3 + 35 * (126 * (w.length + 1) + 92) := by
  have hp := NativeLiteralMatch.circuit_numInstr_le (groupLayout w L i)
  have hPat : (groupLayout w L i).pattern.length = (sources w i).length := by
    simp only [groupLayout, groupPattern, List.length_map]
  rw [hPat] at hp
  have hl := sources_length w i
  simp only [groupCircuit, numInstr_append]
  have hX : numInstr ([[.x (L.coreWire i)]] : Layered n) = 1 := rfl
  rw [hX]
  exact (Nat.add_le_add_left hp 1).trans (by omega)

private def groups {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (active : List (Fin c)) : Layered n :=
  active.flatMap (groupCircuit w L)

/-- Visit every destination in the routing list once and reuse the same workspace. -/
def circuit {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length) : Layered n :=
  groups w L w.dedup

private noncomputable def groupBasis {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (active : List (Fin c)) (x : Qubits n) : Qubits n :=
  Steane.replaceBits L.coreWire x fun i =>
    xor (x (L.coreWire i)) (decide (i ∈ active) && groupBit w L x i)

private theorem groupBasis_off {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (active : List (Fin c)) (x : Qubits n) (j : Fin n) (hj : ¬∃ i, L.coreWire i = j) :
    groupBasis w L active x j = x j :=
  Steane.replaceBits_outside _ _ _ _ hj

private theorem groupBasis_at {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (active : List (Fin c)) (x : Qubits n) (i : Fin c) :
    groupBasis w L active x (L.coreWire i) =
      xor (x (L.coreWire i)) (decide (i ∈ active) && groupBit w L x i) :=
  Steane.replaceBits_inside _ _ _ i

private theorem groupBit_groupBasis {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (active : List (Fin c)) (x : Qubits n) (i : Fin c) :
    groupBit w L (groupBasis w L active x) i = groupBit w L x i := by
  unfold groupBit
  congr 1
  funext j
  rw [groupBasis_off w L active x (L.inputWire j) (fun ⟨a, ha⟩ => L.input_ne_core j a ha.symm)]

private theorem run_groups {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (active : List (Fin c)) (hDistinct : active.Nodup)
    (ψ : QState n) (hClean : Clean L ψ) (x : Qubits n) :
    runLayered (groups w L active) ψ x = ψ (groupBasis w L active x) := by
  induction active generalizing ψ with
  | nil =>
    change ψ x = ψ (groupBasis w L [] x)
    congr 1
    funext j
    by_cases hj : ∃ i, L.coreWire i = j
    · obtain ⟨i, rfl⟩ := hj
      simp only [groupBasis_at, List.not_mem_nil, decide_false, Bool.false_and, Bool.xor_false]
    · exact (groupBasis_off w L [] x j hj).symm
  | cons i active ih =>
    have hs := List.nodup_cons.mp hDistinct
    simp only [groups, List.flatMap_cons, layered_append]
    change runLayered (groups w L active) (runLayered (groupCircuit w L i) ψ) x = _
    rw [ih hs.2 _ (groupCircuit_clean w L i ψ hClean), run_groupCircuit w L i ψ hClean,
      groupBit_groupBasis]
    congr 1
    funext j
    by_cases hj : ∃ a, L.coreWire a = j
    · obtain ⟨a, rfl⟩ := hj
      by_cases ha : a = i
      · subst a
        rw [Function.update_self]
        simp [groupBasis_at, hs.1]
      · rw [Function.update_of_ne (fun h => ha (L.coreWire.injective h))]
        simp [groupBasis_at, ha]
    · rw [Function.update_of_ne (fun h => hj ⟨i, h.symm⟩),
        groupBasis_off w L active x j hj, groupBasis_off w L (i :: active) x j hj]

/-- All groups restore the scratch bank, including when the inputs are in superposition. -/
theorem circuit_clean {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (ψ : QState n) (hClean : Clean L ψ) : Clean L (runLayered (circuit w L) ψ) := by
  intro x j hj
  rw [circuit, run_groups w L _ (List.nodup_dedup _) ψ hClean]
  apply hClean _ j
  rwa [groupBasis_off w L _ x _ (fun ⟨i, hi⟩ => L.core_ne_scratch i j hi)]

private theorem groupBit_xmask {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (msg : Str) (x : Qubits n) (hInput : ∀ j, x (L.inputWire j) = msg.getD j.val false) (i : Fin c) :
    groupBit w L x i = xmask w msg i := by
  simp only [groupBit, xmask, hInput]

private theorem basis_eq_load {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (msg : Str) (x : Qubits n) (hInput : ∀ j, x (L.inputWire j) = msg.getD j.val false) :
    groupBasis w L w.dedup x =
      Steane.replaceBits L.coreWire x (fun i => xor (x (L.coreWire i)) (xmask w msg i)) := by
  funext j
  by_cases hj : ∃ i, L.coreWire i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [groupBasis_at, Steane.replaceBits_inside, groupBit_xmask w L msg x hInput]
    by_cases hi : i ∈ w
    · simp [hi]
    · have hMask := NativePacket.loadMask_off w msg i (fun ⟨a, ha⟩ => hi (ha ▸ List.get_mem w a))
      simp [hMask]
  · rw [groupBasis_off w L _ x _ hj, Steane.replaceBits_outside _ _ _ _ hj]

/-- On a fixed input fiber, the ambient circuit acts by exactly the prover's `loadX` rule.
The formula allows arbitrary entanglement with spectator wires. -/
theorem run_circuit {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (msg : Str) (ψ : QState n) (hClean : Clean L ψ) (x : Qubits n)
    (hInput : ∀ j, x (L.inputWire j) = msg.getD j.val false) :
    runLayered (circuit w L) ψ x =
      loadX w msg (fun y => ψ (Steane.replaceBits L.coreWire x y)) (x ∘ L.coreWire) := by
  rw [circuit, run_groups w L _ (List.nodup_dedup _) ψ hClean, basis_eq_load w L msg x hInput]
  rfl

private theorem groups_numInstr_le {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (active : List (Fin c)) :
    numInstr (groups w L active) ≤ active.length * (3 + 35 * (126 * (w.length + 1) + 92)) := by
  induction active with
  | nil => simp [groups, numInstr]
  | cons i active ih =>
    change numInstr (groupCircuit w L i ++ groups w L active) ≤ _
    rw [numInstr_append, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm (active.length * _) _]
    exact Nat.add_le_add (groupCircuit_numInstr_le w L i) ih

/-- The native instruction count is quadratic in the original routing length,
with only `w.length + 4` reusable scratch wires. -/
theorem circuit_numInstr_le {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length) :
    numInstr (circuit w L) ≤ w.length * (3 + 35 * (126 * (w.length + 1) + 92)) :=
  (groups_numInstr_le w L w.dedup).trans
    (Nat.mul_le_mul_right _ (List.dedup_sublist w).length_le)

theorem circuit_valid {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length) :
    ∀ l ∈ circuit w L, LayerOk l := by
  intro l hl
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hl
  rcases List.mem_append.mp hi with h | h
  · obtain rfl := List.mem_singleton.mp h
    simp [LayerOk]
  · exact NativeLiteralMatch.circuit_valid _ _ h

/-- Place the original data in the core and the loader's input and scratch in a packet bank. -/
def packetLayout {n packet k : ℕ}
    (input : Fin k ↪ Fin packet) (scratch : Fin (k + 4) ↪ Fin packet)
    (hSep : ∀ i j, input i ≠ scratch j) : Layout (n + packet) n k where
  coreWire := NativePacket.coreWire n packet
  inputWire := input.trans (NativePacket.packetWire n packet)
  scratchWire := scratch.trans (NativePacket.packetWire n packet)
  input_ne_core := by
    intro i j h
    have he := congrArg Fin.val h
    change n + (input i).val = j.val at he
    have hj := j.isLt
    omega
  input_ne_scratch := fun i j h => hSep i j ((NativePacket.packetWire n packet).injective h)
  core_ne_scratch := by
    intro i j h
    have he := congrArg Fin.val h
    change i.val = n + (scratch j).val at he
    have hi := i.isLt
    omega

/-- A packet storing the classical source word remains exactly intact after the OR loader.
The data is changed by the original `loadX`, including repeated destinations. -/
theorem withPacket_run {n packet : ℕ} (w : List (Fin n))
    (input : Fin w.length ↪ Fin packet) (scratch : Fin (w.length + 4) ↪ Fin packet)
    (hSep : ∀ i j, input i ≠ scratch j) (msg : Str) (ψ : QState n)
    (a : Qubits packet) (hInput : ∀ i, a (input i) = msg.getD i.val false)
    (hScratch : ∀ j, a (scratch j) = false) :
    runLayered (circuit w (packetLayout input scratch hSep)) (NativePacket.withPacket ψ a) =
      NativePacket.withPacket (loadX w msg ψ) a := by
  let L : Layout (n + packet) n w.length := packetLayout input scratch hSep
  change runLayered (circuit w L) (NativePacket.withPacket ψ a) = _
  have hClean : Clean L (NativePacket.withPacket ψ a) := by
    intro x j hj
    unfold NativePacket.withPacket
    rw [if_neg]
    intro hx
    have he : x (L.scratchWire j) = a (scratch j) := congrFun hx (scratch j)
    rw [hScratch, hj] at he
    contradiction
  funext x
  rw [circuit, run_groups w L _ (List.nodup_dedup _) _ hClean]
  have hPreserve : groupBasis w L w.dedup x ∘ NativePacket.packetWire n packet =
      x ∘ NativePacket.packetWire n packet := by
    funext j
    apply groupBasis_off
    rintro ⟨i, hi⟩
    have he := congrArg Fin.val hi
    change i.val = n + j.val at he
    have hi' := i.isLt
    omega
  simp only [NativePacket.withPacket, hPreserve]
  by_cases hx : x ∘ NativePacket.packetWire n packet = a
  · simp only [if_pos hx]
    have hi' : ∀ j, x (L.inputWire j) = msg.getD j.val false :=
      fun j => (congrFun hx (input j)).trans (hInput j)
    rw [basis_eq_load w L msg x hi']
    simp only [loadX]
    apply congrArg ψ
    funext i
    exact Steane.replaceBits_inside _ _ _ i
  · simp only [if_neg hx]

end QSampVerif.NativeGroupedOr
