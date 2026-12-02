import Theorems.Lem_QSampVerif_RealExactGadgets

set_option autoImplicit false

namespace QSampVerif.RealInstr

open QAlgorithms
open scoped Matrix

private def toggle {n : ℕ} (i : Fin n) (p : Qubits n → Bool) (x : Qubits n) : Qubits n :=
  Function.update x i (xor (x i) (p x))

private theorem toggle_twice {n : ℕ} (i : Fin n) (p : Qubits n → Bool)
    (h : ∀ x b, p (Function.update x i b) = p x) : Function.Involutive (toggle i p) := by
  intro x
  simp [toggle, h, Function.update_idem, Function.update_eq_self]

private inductive PatternStep (n : ℕ) where
  | enable (flag : Fin n)
  | absorb (previous data output : Fin n) (desired : Bool)

private def PatternStep.word {n : ℕ} (z a : Fin n) : PatternStep n → List (RealInstr n)
  | .enable i => xWord i z a
  | .absorb p i k b => if b then ccxWord p i k else xWord i z a ++ ccxWord p i k ++ xWord i z a

private def PatternStep.apply {n : ℕ} (z : Fin n) : PatternStep n → Qubits n → Qubits n
  | .enable i => toggle i fun x => !x z
  | .absorb p i k b => toggle k fun x => x p && xor (x i) (!b && !x z)

private def PatternStep.Valid {n : ℕ} (z a : Fin n) : PatternStep n → Prop
  | .enable i => i ≠ z ∧ i ≠ a ∧ z ≠ a
  | .absorb p i k _ => p ≠ i ∧ p ≠ k ∧ i ≠ k ∧ k ≠ z ∧ i ≠ z ∧ i ≠ a ∧ z ≠ a

private theorem PatternStep.involutive {n : ℕ} {z a : Fin n} {g : PatternStep n} (h : g.Valid z a) :
    Function.Involutive (g.apply z) := by
  cases g with
  | enable i =>
    apply toggle_twice
    intro x b
    simp [Function.update_of_ne h.1.symm]
  | absorb p i k b =>
    obtain ⟨_, hpk, hik, hkz, _, _, _⟩ := h
    apply toggle_twice
    intro x bit
    simp [Function.update_of_ne hpk, Function.update_of_ne hik, Function.update_of_ne hkz.symm]

private theorem PatternStep.word_apply {n : ℕ} {z a : Fin n} {g : PatternStep n} (h : g.Valid z a)
    (ψ : Qubits n → ℝ) : evalWord (g.word z a) ψ = fun x => ψ (g.apply z x) := by
  cases g with
  | enable i => exact xWord_apply i z a h.1 h.2.1 h.2.2 ψ
  | absorb p i k b =>
    obtain ⟨hpi, hpk, hik, hkz, hiz, hia, hza⟩ := h
    cases b
    · simp only [PatternStep.word, Bool.false_eq_true, if_false, evalWord_append,
        ccxWord_apply p i k hpk hik, xWord_apply i z a hiz hia hza, PatternStep.apply,
        Bool.not_false, Bool.true_and, toggle]
      funext x
      apply congrArg ψ
      funext j
      by_cases hji : j = i
      · subst j
        simp [Function.update_of_ne hik, Function.update_of_ne hiz.symm, Function.update_of_ne hkz.symm]
      · by_cases hjk : j = k
        · subst j
          simp [Function.update_of_ne hik, Function.update_of_ne hik.symm, Function.update_of_ne hpi]
        · simp [Function.update_of_ne hji, Function.update_of_ne hjk]
    · simp [PatternStep.word, ccxWord_apply p i k hpk hik, PatternStep.apply, toggle]

private theorem PatternStep.word_distinct {n : ℕ} {z a : Fin n} {g : PatternStep n}
    (h : g.Valid z a) : ∀ instr ∈ g.word z a, instr.DistinctWires := by
  cases g with
  | enable i => exact xWord_distinct i z a h.1 h.2.1 h.2.2
  | absorb p i k b =>
    obtain ⟨hpi, hpk, hik, _, hiz, hia, hza⟩ := h
    have hc := ccxWord_distinct p i k hpi hpk hik
    have hx := xWord_distinct i z a hiz hia hza
    cases b <;> simp [PatternStep.word] <;> grind

private theorem PatternStep.word_length {n : ℕ} (z a : Fin n) (g : PatternStep n) :
    (g.word z a).length ≤ 63 := by
  cases g with
  | enable i => simp [PatternStep.word]
  | absorb p i k b => cases b <;> simp [PatternStep.word]

private theorem PatternStep.reverse_apply {n : ℕ} {z a : Fin n} {g : PatternStep n} (h : g.Valid z a)
    (ψ : Qubits n → ℝ) : evalWord (g.word z a).reverse ψ = fun x => ψ (g.apply z x) := by
  have hTwice : evalWord (g.word z a) (evalWord (g.word z a) ψ) = ψ := by
    rw [PatternStep.word_apply h, PatternStep.word_apply h]
    funext x
    exact congrArg ψ (PatternStep.involutive h x)
  calc
    evalWord (g.word z a).reverse ψ =
        evalWord (g.word z a).reverse (evalWord (g.word z a) (evalWord (g.word z a) ψ)) := by rw [hTwice]
    _ = evalWord (g.word z a) ψ := evalWord_reverse_after ..
    _ = _ := PatternStep.word_apply h ψ

private def patternWord {n : ℕ} (z a : Fin n) (steps : List (PatternStep n)) : List (RealInstr n) :=
  steps.flatMap (PatternStep.word z a)

private def runPattern {n : ℕ} (z : Fin n) (steps : List (PatternStep n)) (x : Qubits n) : Qubits n :=
  steps.foldl (fun v g => g.apply z v) x

private theorem patternWord_reverse_apply {n : ℕ} {z a : Fin n} (steps : List (PatternStep n))
    (h : ∀ g ∈ steps, g.Valid z a) (ψ : Qubits n → ℝ) :
    evalWord (patternWord z a steps).reverse ψ = fun x => ψ (runPattern z steps x) := by
  induction steps with
  | nil => rfl
  | cons g steps ih =>
    change evalWord ((g.word z a ++ patternWord z a steps).reverse) ψ = _
    rw [List.reverse_append, evalWord_append, PatternStep.reverse_apply (h g List.mem_cons_self),
      ih (fun g hg => h g (List.mem_cons_of_mem _ hg))]
    rfl

private theorem compiled_sign {n : ℕ} {z a k : Fin n} (steps : List (PatternStep n))
    (h : ∀ g ∈ steps, g.Valid z a) (hkz : k ≠ z) (hka : k ≠ a) (hza : z ≠ a) (ψ : Qubits n → ℝ) :
    evalWord (patternWord z a steps ++ zWord k z a ++ (patternWord z a steps).reverse) ψ =
      fun x => if !(runPattern z steps x) z && (runPattern z steps x) k then -ψ x else ψ x := by
  simp only [evalWord_append, patternWord_reverse_apply steps h, zWord_apply k z a hkz hka hza]
  have he := evalWord_reverse_after (patternWord z a steps) ψ
  rw [patternWord_reverse_apply steps h] at he
  simp_rw [congrFun he]

private def andSteps {n : ℕ} : (p : List (Fin n × Bool)) →
    (Fin (p.length + 1) ↪ Fin n) → List (PatternStep n)
  | [], _ => []
  | (i, b) :: p, flags =>
    .absorb (flags 0) i (flags (Fin.succ 0)) b :: andSteps p ((Fin.succEmb _).trans flags)

private theorem andSteps_length {n : ℕ} (p : List (Fin n × Bool)) (flags : Fin (p.length + 1) ↪ Fin n) :
    (andSteps p flags).length = p.length := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨i, b⟩
    simp [andSteps, ih]

private theorem andSteps_valid {n : ℕ} (p : List (Fin n × Bool)) (flags : Fin (p.length + 1) ↪ Fin n)
    (z a : Fin n) (hza : z ≠ a) (hFlagZ : ∀ j, flags j ≠ z)
    (hDataZ : ∀ t ∈ p, t.1 ≠ z) (hDataA : ∀ t ∈ p, t.1 ≠ a)
    (hDataFlags : ∀ t ∈ p, ∀ j, t.1 ≠ flags j) :
    ∀ g ∈ andSteps p flags, g.Valid z a := by
  induction p with
  | nil => simp [andSteps]
  | cons t p ih =>
    rcases t with ⟨i, b⟩
    intro g hg
    simp only [andSteps, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact ⟨(hDataFlags _ List.mem_cons_self 0).symm,
        fun h => Fin.succ_ne_zero 0 (flags.injective h).symm,
        hDataFlags _ List.mem_cons_self _, hFlagZ _, hDataZ _ List.mem_cons_self,
        hDataA _ List.mem_cons_self, hza⟩
    · exact ih _ (fun j => hFlagZ j.succ)
        (fun t ht => hDataZ t (List.mem_cons_of_mem _ ht))
        (fun t ht => hDataA t (List.mem_cons_of_mem _ ht))
        (fun t ht j => hDataFlags t (List.mem_cons_of_mem _ ht) j.succ) g hg

private theorem runPattern_cons {n : ℕ} (z : Fin n) (g : PatternStep n) (steps : List (PatternStep n))
    (x : Qubits n) : runPattern z (g :: steps) x = runPattern z steps (g.apply z x) := rfl

private theorem andSteps_preserve_z {n : ℕ} (p : List (Fin n × Bool)) (flags : Fin (p.length + 1) ↪ Fin n)
    (z : Fin n) (hFlagZ : ∀ j, flags j ≠ z) (x : Qubits n) :
    runPattern z (andSteps p flags) x z = x z := by
  induction p generalizing x with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨i, b⟩
    rw [andSteps, runPattern_cons, ih _ (fun j => hFlagZ j.succ)]
    exact Function.update_of_ne (hFlagZ _).symm ..

private theorem all_congr_of_mem {α : Type*} (l : List α) (f g : α → Bool)
    (h : ∀ a ∈ l, f a = g a) : l.all f = l.all g := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun hf a ha => h a ha ▸ hf a ha, fun hg a ha => (h a ha).symm ▸ hg a ha⟩

private theorem andSteps_correct {n : ℕ} (p : List (Fin n × Bool)) (flags : Fin (p.length + 1) ↪ Fin n)
    (z : Fin n) (hFlagZ : ∀ j, flags j ≠ z) (hDataFlags : ∀ t ∈ p, ∀ j, t.1 ≠ flags j)
    (x : Qubits n) (hZ : x z = false) (hTail : ∀ j : Fin p.length, x (flags j.succ) = false) :
    runPattern z (andSteps p flags) x (flags (Fin.last p.length)) =
      (x (flags 0) && p.all (fun t => x t.1 == t.2)) := by
  induction p generalizing x with
  | nil => simp [andSteps, runPattern, Fin.last_zero]
  | cons t p ih =>
    rcases t with ⟨i, b⟩
    let tailFlags : Fin (p.length + 1) ↪ Fin n := (Fin.succEmb _).trans flags
    let y := (PatternStep.absorb (flags 0) i (flags (Fin.succ 0)) b).apply z x
    have hyz : y z = false := (Function.update_of_ne (hFlagZ _).symm ..).trans hZ
    have hytail : ∀ j : Fin p.length, y (tailFlags j.succ) = false := by
      intro j
      have hne : tailFlags j.succ ≠ flags (Fin.succ 0) := by
        exact fun h => Fin.succ_ne_zero j (Fin.succ_injective _ (flags.injective h))
      exact (Function.update_of_ne hne ..).trans (hTail j.succ)
    have hyd : ∀ t ∈ p, y t.1 = x t.1 := by
      intro t ht
      exact Function.update_of_ne (hDataFlags t (List.mem_cons_of_mem _ ht) _) ..
    have hy0 : y (tailFlags 0) = (x (flags 0) && (x i == b)) := by
      change Function.update x (flags (Fin.succ 0))
        (xor (x (flags (Fin.succ 0))) (x (flags 0) && xor (x i) (!b && !x z)))
        (flags (Fin.succ 0)) = _
      rw [Function.update_self, hTail 0, hZ]
      cases b <;> cases x i <;> simp
    have hall : p.all (fun t => y t.1 == t.2) = p.all (fun t => x t.1 == t.2) :=
      all_congr_of_mem _ _ _ fun t ht => congrArg (fun b => b == t.2) (hyd t ht)
    have hlast : tailFlags (Fin.last p.length) = flags (Fin.last ((i, b) :: p).length) := by
      change flags (Fin.succ (Fin.last p.length)) = _
      rw [Fin.succ_last]
      rfl
    rw [andSteps, runPattern_cons]
    change runPattern z (andSteps p tailFlags) y (flags (Fin.last ((i, b) :: p).length)) = _
    rw [← hlast, ih tailFlags (fun j => hFlagZ j.succ)
      (fun t ht j => hDataFlags t (List.mem_cons_of_mem _ ht) j.succ) y hyz hytail, hy0, hall]
    simp [Bool.and_assoc]

private def reflectionSteps {n : ℕ} (p : List (Fin n × Bool)) (flags : Fin (p.length + 1) ↪ Fin n) :
    List (PatternStep n) :=
  .enable (flags 0) :: andSteps p flags

/-- The phase reflection that negates amplitudes matching a specified binary pattern.
The first and subsequent flags are scratch wires, `z` is a zero scratch wire, and `a` is a borrowed
wire that can start in either state. The reversed computation uncomputes the flags. -/
def basisReflectionWord {n : ℕ} (p : List (Fin n × Bool)) (flags : Fin (p.length + 1) ↪ Fin n) (z a : Fin n) :
    List (RealInstr n) :=
  let compute := patternWord z a (reflectionSteps p flags)
  compute ++ zWord (flags (Fin.last p.length)) z a ++ compute.reverse

/-- The reflection's forward steps, indexed by the position of the pattern bit. -/
def basisReflectionRows {n : ℕ} (p : List (Fin n × Bool)) (flags : Fin (p.length + 1) ↪ Fin n)
    (z a : Fin n) : List (List (RealInstr n)) :=
  List.ofFn fun j : Fin p.length =>
    let wire := (p.get j).1
    let toffoli := ccxWord (flags j.castSucc) wire (flags j.succ)
    if (p.get j).2 then toffoli else xWord wire z a ++ toffoli ++ xWord wire z a

private theorem patternWord_eq_rows {n : ℕ} (p : List (Fin n × Bool))
    (flags : Fin (p.length + 1) ↪ Fin n) (z a : Fin n) :
    patternWord z a (andSteps p flags) = (basisReflectionRows p flags z a).flatten := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨i, b⟩
    simp only [andSteps, patternWord, List.flatMap_cons, basisReflectionRows, List.ofFn_succ,
      List.flatten_cons, PatternStep.word]
    congr 1
    exact ih ((Fin.succEmb _).trans flags)

/-- The explicit compute, phase, and uncompute decomposition used by the classical serializer. -/
theorem basisReflectionWord_eq_rows {n : ℕ} (p : List (Fin n × Bool))
    (flags : Fin (p.length + 1) ↪ Fin n) (z a : Fin n) :
    let forward := xWord (flags 0) z a ++ (basisReflectionRows p flags z a).flatten
    basisReflectionWord p flags z a =
      forward ++ zWord (flags (Fin.last p.length)) z a ++ forward.reverse := by
  dsimp only [basisReflectionWord]
  rw [show patternWord z a (reflectionSteps p flags) =
    xWord (flags 0) z a ++ patternWord z a (andSteps p flags) from rfl, patternWord_eq_rows]

private theorem reflectionSteps_valid {n : ℕ} (p : List (Fin n × Bool)) (flags : Fin (p.length + 1) ↪ Fin n)
    (z a : Fin n) (hza : z ≠ a) (hFlagZ : ∀ j, flags j ≠ z) (hFlagA : ∀ j, flags j ≠ a)
    (hDataZ : ∀ t ∈ p, t.1 ≠ z) (hDataA : ∀ t ∈ p, t.1 ≠ a)
    (hDataFlags : ∀ t ∈ p, ∀ j, t.1 ≠ flags j) :
    ∀ g ∈ reflectionSteps p flags, g.Valid z a := by
  intro g hg
  simp only [reflectionSteps, List.mem_cons] at hg
  rcases hg with rfl | hg
  · exact ⟨hFlagZ 0, hFlagA 0, hza⟩
  · exact andSteps_valid p flags z a hza hFlagZ hDataZ hDataA hDataFlags g hg

private theorem patternWord_length {n : ℕ} (z a : Fin n) (steps : List (PatternStep n)) :
    (patternWord z a steps).length ≤ 63 * steps.length := by
  induction steps with
  | nil => simp [patternWord]
  | cons g steps ih =>
    change (g.word z a ++ patternWord z a steps).length ≤ 63 * (g :: steps).length
    have hg := PatternStep.word_length z a g
    simp only [List.length_append, List.length_cons, Nat.mul_succ]
    omega

theorem basisReflectionWord_length {n : ℕ} (p : List (Fin n × Bool)) (flags : Fin (p.length + 1) ↪ Fin n)
    (z a : Fin n) : (basisReflectionWord p flags z a).length ≤ 126 * p.length + 92 := by
  have h := patternWord_length z a (andSteps p flags)
  rw [andSteps_length] at h
  unfold basisReflectionWord
  simp only [List.length_append, List.length_reverse, zWord_length]
  change ((xWord (flags 0) z a ++ patternWord z a (andSteps p flags)).length + 32) +
    (xWord (flags 0) z a ++ patternWord z a (andSteps p flags)).length ≤ _
  simp only [List.length_append, xWord_length]
  omega

theorem basisReflectionWord_distinct {n : ℕ} (p : List (Fin n × Bool)) (flags : Fin (p.length + 1) ↪ Fin n)
    (z a : Fin n) (hza : z ≠ a) (hFlagZ : ∀ j, flags j ≠ z) (hFlagA : ∀ j, flags j ≠ a)
    (hDataZ : ∀ t ∈ p, t.1 ≠ z) (hDataA : ∀ t ∈ p, t.1 ≠ a)
    (hDataFlags : ∀ t ∈ p, ∀ j, t.1 ≠ flags j) :
    ∀ instr ∈ basisReflectionWord p flags z a, instr.DistinctWires := by
  have hc : ∀ instr ∈ patternWord z a (reflectionSteps p flags), instr.DistinctWires := by
    intro instr h
    obtain ⟨g, hg, hi⟩ := List.mem_flatMap.mp h
    exact PatternStep.word_distinct (reflectionSteps_valid p flags z a hza hFlagZ hFlagA hDataZ hDataA
      hDataFlags g hg) instr hi
  intro instr h
  simp only [basisReflectionWord, List.mem_append, List.mem_reverse] at h
  rcases h with (h | h) | h
  · exact hc instr h
  · exact zWord_distinct _ z a (hFlagZ _) (hFlagA _) hza instr h
  · exact hc instr h

private theorem reflectionSteps_correct {n : ℕ} (p : List (Fin n × Bool)) (flags : Fin (p.length + 1) ↪ Fin n)
    (z : Fin n) (hFlagZ : ∀ j, flags j ≠ z) (hDataFlags : ∀ t ∈ p, ∀ j, t.1 ≠ flags j)
    (x : Qubits n) (hZ : x z = false) (hFlags : ∀ j, x (flags j) = false) :
    runPattern z (reflectionSteps p flags) x z = false ∧
    runPattern z (reflectionSteps p flags) x (flags (Fin.last p.length)) =
      p.all (fun t => x t.1 == t.2) := by
  let y := (PatternStep.enable (flags 0)).apply z x
  have hyz : y z = false := (Function.update_of_ne (hFlagZ 0).symm ..).trans hZ
  have hyTail : ∀ j : Fin p.length, y (flags j.succ) = false := by
    intro j
    have hne : flags j.succ ≠ flags 0 := fun h => Fin.succ_ne_zero j (flags.injective h)
    exact (Function.update_of_ne hne ..).trans (hFlags j.succ)
  have hy0 : y (flags 0) = true := by
    simp [y, PatternStep.apply, toggle, hFlags, hZ]
  have hall : p.all (fun t => y t.1 == t.2) = p.all (fun t => x t.1 == t.2) := by
    have hd : ∀ t ∈ p, y t.1 = x t.1 := fun t ht => Function.update_of_ne (hDataFlags t ht 0) ..
    exact all_congr_of_mem _ _ _ fun t ht => congrArg (fun b => b == t.2) (hd t ht)
  change runPattern z (andSteps p flags) y z = false ∧
    runPattern z (andSteps p flags) y (flags (Fin.last p.length)) = _
  constructor
  · rw [andSteps_preserve_z p flags z hFlagZ, hyz]
  · rw [andSteps_correct p flags z hFlagZ hDataFlags y hyz hyTail, hy0, hall, Bool.true_and]

/-- On inputs supported on zero scratch wires, the reflection acts diagonally on all wires.
The flags and the borrowed and zero scratch wires are therefore restored. -/
theorem basisReflectionWord_apply {n : ℕ} (p : List (Fin n × Bool)) (flags : Fin (p.length + 1) ↪ Fin n)
    (z a : Fin n) (hza : z ≠ a) (hFlagZ : ∀ j, flags j ≠ z) (hFlagA : ∀ j, flags j ≠ a)
    (hDataZ : ∀ t ∈ p, t.1 ≠ z) (hDataA : ∀ t ∈ p, t.1 ≠ a)
    (hDataFlags : ∀ t ∈ p, ∀ j, t.1 ≠ flags j) (ψ : Qubits n → ℝ)
    (hClean : ∀ x, (x z = true ∨ ∃ j, x (flags j) = true) → ψ x = 0) :
    evalWord (basisReflectionWord p flags z a) ψ =
      fun x => if p.all (fun t => x t.1 == t.2) then -ψ x else ψ x := by
  have hv := reflectionSteps_valid p flags z a hza hFlagZ hFlagA hDataZ hDataA hDataFlags
  unfold basisReflectionWord
  rw [compiled_sign (reflectionSteps p flags) hv (hFlagZ _) (hFlagA _) hza]
  funext x
  by_cases h : x z = true ∨ ∃ j, x (flags j) = true
  · simp [hClean x h]
  · have hz : x z = false := Bool.eq_false_iff.mpr (fun ht => h (.inl ht))
    have hf : ∀ j, x (flags j) = false := fun j =>
      Bool.eq_false_iff.mpr (fun ht => h (.inr ⟨j, ht⟩))
    obtain ⟨hz', hf'⟩ := reflectionSteps_correct p flags z hFlagZ hDataFlags x hz hf
    simp [hz', hf']

/-- On each basis state with zero scratch wires the matrix has the required diagonal entry. -/
theorem basisReflectionWord_matrix_column {n : ℕ} (p : List (Fin n × Bool))
    (flags : Fin (p.length + 1) ↪ Fin n) (z a : Fin n) (hza : z ≠ a)
    (hFlagZ : ∀ j, flags j ≠ z) (hFlagA : ∀ j, flags j ≠ a)
    (hDataZ : ∀ t ∈ p, t.1 ≠ z) (hDataA : ∀ t ∈ p, t.1 ≠ a)
    (hDataFlags : ∀ t ∈ p, ∀ j, t.1 ≠ flags j) (x y : Qubits n)
    (hyz : y z = false) (hyf : ∀ j, y (flags j) = false) :
    wordMatrix (basisReflectionWord p flags z a) x y =
      if x = y then (if p.all (fun t => y t.1 == t.2) then -1 else 1) else 0 := by
  have hs : ∀ u, (u z = true ∨ ∃ j, u (flags j) = true) → Pi.single (M := fun _ : Qubits n => ℝ) y 1 u = 0 := by
    intro u hu
    apply Pi.single_eq_of_ne
    intro h
    subst u
    rcases hu with h | ⟨j, h⟩
    · simp [hyz] at h
    · simp [hyf] at h
  have he := congrFun (basisReflectionWord_apply p flags z a hza hFlagZ hFlagA hDataZ hDataA hDataFlags _
    hs) x
  rw [← mulVec_wordMatrix, Matrix.mulVec_single_one] at he
  refine he.trans ?_
  by_cases h : x = y
  · subst x
    simp
  · simp [h]

/-- A circuit working on the zero scratch subspace can compose with the reflection matrix
by replacing that reflection by the ideal diagonal phase matrix. -/
theorem basisReflectionWord_mul_cleanProjection {n : ℕ} (p : List (Fin n × Bool))
    (flags : Fin (p.length + 1) ↪ Fin n) (z a : Fin n) (hza : z ≠ a)
    (hFlagZ : ∀ j, flags j ≠ z) (hFlagA : ∀ j, flags j ≠ a)
    (hDataZ : ∀ t ∈ p, t.1 ≠ z) (hDataA : ∀ t ∈ p, t.1 ≠ a)
    (hDataFlags : ∀ t ∈ p, ∀ j, t.1 ≠ flags j) :
    let clean := Matrix.diagonal fun x : Qubits n => if x z = false ∧ ∀ j, x (flags j) = false then (1 : ℝ) else 0
    let selected := Matrix.diagonal fun x : Qubits n => if p.all (fun t => x t.1 == t.2) then (1 : ℝ) else 0
    wordMatrix (basisReflectionWord p flags z a) * clean = (1 - 2 • selected) * clean := by
  dsimp only
  ext x y
  simp only [Matrix.mul_diagonal, Matrix.sub_apply, Matrix.smul_apply]
  split_ifs with h
  · rw [basisReflectionWord_matrix_column p flags z a hza hFlagZ hFlagA hDataZ hDataA hDataFlags x y h.1 h.2]
    by_cases hxy : x = y
    · subst x
      simp only [Matrix.one_apply_eq, Matrix.diagonal_apply_eq, mul_one]
      cases hp : p.all (fun t => y t.1 == t.2) <;> simp only [Bool.false_eq_true, if_false, if_true] <;> norm_num
    · simp [hxy]
  · simp

end QSampVerif.RealInstr
