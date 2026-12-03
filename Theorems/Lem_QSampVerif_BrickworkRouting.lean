import Theorems.Lem_QSampVerif_BrickworkRowLayout
import Definitions.QSampVerif_SteaneEncoder
import Theorems.Lem_QSampVerif_ProverNormalization

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- Relabel circuit wires by a permutation while leaving their amplitudes intact. -/
def permuteCircuitState {n : ℕ} (e : Equiv.Perm (Fin n)) (ψ : QState n) : QState n :=
  fun x => ψ (x ∘ e)

private theorem update_permute {n : ℕ} (e : Equiv.Perm (Fin n)) (x : Qubits n) (i : Fin n) (b : Bool) :
    Function.update x (e i) b ∘ e = Function.update (x ∘ e) i b := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.update_of_ne h, Function.update_of_ne (show e j ≠ e i from fun he => h (e.injective he))]

/-- Every native gate respects the same wire embedding, including the ordered
control and target of CNOT. -/
theorem permuteCircuitState_instr {n : ℕ} (e : Equiv.Perm (Fin n)) (g : Instr n) (ψ : QState n) :
    (Steane.embedInstr e.toEmbedding g).apply (permuteCircuitState e ψ) = permuteCircuitState e (g.apply ψ) := by
  funext x
  cases g <;> simp [Steane.embedInstr, Instr.apply, permuteCircuitState, apply1, cnotState, update_permute]

theorem permuteCircuitState_mul {n : ℕ} (e f : Equiv.Perm (Fin n)) (ψ : QState n) :
    permuteCircuitState e (permuteCircuitState f ψ) = permuteCircuitState (e * f) ψ := by
  funext x
  rfl

theorem permuteCircuitState_one {n : ℕ} (ψ : QState n) : permuteCircuitState 1 ψ = ψ := by
  funext x
  rfl

/-- Three native CNOT operations implement a wire transposition. -/
def brickworkSwap {n : ℕ} (i j : Fin n) (h : i ≠ j) : List (Instr n) :=
  [.cnot i j h, .cnot j i h.symm, .cnot i j h]

theorem brickworkSwap_run {n : ℕ} (i j : Fin n) (h : i ≠ j) (ψ : QState n) :
    runLayer (brickworkSwap i j h) ψ = permuteCircuitState (Equiv.swap i j) ψ := by
  funext x
  let flip (x : Qubits n) (a b : Fin n) := Function.update x b (xor (x b) (x a))
  change ψ (flip (flip (flip x i j) j i) i j) = ψ (x ∘ Equiv.swap i j)
  apply congrArg ψ
  funext k
  by_cases hki : k = i
  · subst k
    simp only [flip, Function.update_of_ne h, Function.update_of_ne h.symm, Function.update_self,
      Function.comp_apply, Equiv.swap_apply_left]
    cases x i <;> cases x j <;> rfl
  · by_cases hkj : k = j
    · subst k
      simp only [flip, Function.update_of_ne h, Function.update_of_ne h.symm, Function.update_self,
        Function.comp_apply, Equiv.swap_apply_right]
      cases x i <;> cases x j <;> rfl
    · simp [flip, Function.update_of_ne hki, Function.update_of_ne hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]

private theorem runLayer_append {n : ℕ} (u v : List (Instr n)) (ψ : QState n) :
    runLayer (u ++ v) ψ = runLayer v (runLayer u ψ) := List.foldl_append

/-- A transposition between the endpoints of a row interval, expressed entirely
as swaps between consecutive rows. The center case uses only one swap. -/
def brickworkSwapInterval {n : ℕ} (start distance : ℕ) (h : start + distance < n) : List (Instr n) :=
  match distance with
  | 0 => []
  | 1 => brickworkSwap ⟨start, by omega⟩ ⟨start + 1, h⟩ (by
      intro he
      have hv := congrArg Fin.val he
      change start = start + 1 at hv
      omega)
  | d + 2 =>
      let edge := brickworkSwap ⟨start, by omega⟩ ⟨start + 1, by omega⟩
        (by
          intro he
          have hv := congrArg Fin.val he
          change start = start + 1 at hv
          omega)
      edge ++ brickworkSwapInterval (start + 1) (d + 1) (by omega) ++ edge
termination_by distance

private theorem related_swaps {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) : Equiv.swap a b * Equiv.swap b c * Equiv.swap a b = Equiv.swap a c := by
  apply Equiv.ext
  intro x
  by_cases hxa : x = a
  · subst x
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  · by_cases hxb : x = b
    · subst x
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hac,
        Equiv.swap_apply_of_ne_of_ne hab.symm hbc]
    · by_cases hxc : x = c
      · subst x
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
      · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxa hxb,
          Equiv.swap_apply_of_ne_of_ne hxb hxc, Equiv.swap_apply_of_ne_of_ne hxa hxc]

theorem brickworkSwapInterval_run {n : ℕ} (start distance : ℕ) (h : start + distance < n)
    (ψ : QState n) : runLayer (brickworkSwapInterval start distance h) ψ =
      permuteCircuitState (Equiv.swap ⟨start, by omega⟩ ⟨start + distance, h⟩) ψ := by
  induction distance using Nat.strong_induction_on generalizing start ψ with
  | h distance ih =>
    cases distance with
    | zero =>
      rw [brickworkSwapInterval]
      simp [runLayer, Equiv.swap_self] <;> rfl
    | succ distance =>
      cases distance with
      | zero => rw [brickworkSwapInterval]; exact brickworkSwap_run _ _ _ _
      | succ d =>
        rw [brickworkSwapInterval, runLayer_append, runLayer_append, brickworkSwap_run]
        rw [ih (d + 1) (by omega), brickworkSwap_run, permuteCircuitState_mul, permuteCircuitState_mul]
        congr 1
        let a : Fin n := ⟨start, by omega⟩
        let b : Fin n := ⟨start + 1, by omega⟩
        let c : Fin n := ⟨start + 1 + (d + 1), by omega⟩
        let z : Fin n := ⟨start + (d + 1 + 1), h⟩
        have hc : c = z := Fin.ext (by change start + 1 + (d + 1) = start + (d + 1 + 1); omega)
        have hab : a ≠ b := by intro he; have hv := congrArg Fin.val he; dsimp only [a, b] at hv; omega
        have hbc : b ≠ c := by intro he; have hv := congrArg Fin.val he; dsimp only [b, c] at hv; omega
        have hac : a ≠ c := by intro he; have hv := congrArg Fin.val he; dsimp only [a, c] at hv; omega
        change Equiv.swap a b * Equiv.swap b c * Equiv.swap a b = Equiv.swap a z
        rw [← hc]
        exact related_swaps a b c hab hbc hac

/-- The vertical compiler only needs CNOTs between adjacent rows. -/
def BrickworkAdjacent {n : ℕ} : Instr n → Prop
  | .cnot i j _ => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | _ => True

theorem brickworkSwap_adjacent {n : ℕ} (i j : Fin n) (h : i ≠ j) (next : i.val + 1 = j.val)
    {g : Instr n} (hg : g ∈ brickworkSwap i j h) : BrickworkAdjacent g := by
  simp only [brickworkSwap, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp [BrickworkAdjacent, next]

theorem brickworkSwapInterval_adjacent {n : ℕ} (start distance : ℕ) (h : start + distance < n) :
    ∀ g ∈ brickworkSwapInterval start distance h, BrickworkAdjacent g := by
  induction distance using Nat.strong_induction_on generalizing start with
  | h distance ih =>
    cases distance with
    | zero => simp [brickworkSwapInterval]
    | succ distance =>
      cases distance with
      | zero =>
        rw [brickworkSwapInterval]
        exact fun _ hg => brickworkSwap_adjacent _ _ _ rfl hg
      | succ d =>
        rw [brickworkSwapInterval]
        simp only [List.mem_append]
        intro g hg
        rcases hg with (hFirst | hMiddle) | hLast
        · exact brickworkSwap_adjacent _ _ _ rfl hFirst
        · exact ih (d + 1) (by omega) (start + 1) (by omega) g hMiddle
        · exact brickworkSwap_adjacent _ _ _ rfl hLast

theorem brickworkSwapInterval_length_le {n : ℕ} (start distance : ℕ) (h : start + distance < n) :
    (brickworkSwapInterval start distance h).length ≤ 6 * distance := by
  induction distance using Nat.strong_induction_on generalizing start with
  | h distance ih =>
    cases distance with
    | zero => simp [brickworkSwapInterval]
    | succ distance =>
      cases distance with
      | zero => simp [brickworkSwapInterval, brickworkSwap]
      | succ d =>
        rw [brickworkSwapInterval]
        have he := ih (d + 1) (by omega) (start + 1) (by omega)
        simp only [List.length_append, brickworkSwap, List.length_cons, List.length_nil]
        omega

/-- Route either ordering of the same two coordinates. -/
def brickworkWireSwap {n : ℕ} (i j : Fin n) : List (Instr n) :=
  if h : i.val ≤ j.val then brickworkSwapInterval i.val (j.val - i.val) (by have := j.isLt; omega)
  else brickworkSwapInterval j.val (i.val - j.val) (by have := i.isLt; omega)

theorem brickworkWireSwap_run {n : ℕ} (i j : Fin n) (ψ : QState n) :
    runLayer (brickworkWireSwap i j) ψ = permuteCircuitState (Equiv.swap i j) ψ := by
  unfold brickworkWireSwap
  split
  · next hij =>
    rw [brickworkSwapInterval_run]
    have hEnd : (⟨i.val + (j.val - i.val), by have := j.isLt; omega⟩ : Fin n) = j :=
      Fin.ext (by change i.val + (j.val - i.val) = j.val; omega)
    rw [hEnd]
  · next hij =>
    rw [brickworkSwapInterval_run]
    have hEnd : (⟨j.val + (i.val - j.val), by have := i.isLt; omega⟩ : Fin n) = i :=
      Fin.ext (by change j.val + (i.val - j.val) = i.val; omega)
    rw [hEnd, Equiv.swap_comm j i]

theorem brickworkWireSwap_adjacent {n : ℕ} (i j : Fin n) (g : Instr n) (hg : g ∈ brickworkWireSwap i j) :
    BrickworkAdjacent g := by
  unfold brickworkWireSwap at hg
  split at hg <;> exact brickworkSwapInterval_adjacent _ _ _ _ hg

theorem brickworkWireSwap_length_le {n : ℕ} (i j : Fin n) : (brickworkWireSwap i j).length ≤ 6 * n := by
  unfold brickworkWireSwap
  split
  · exact (brickworkSwapInterval_length_le _ _ _).trans (by have := j.isLt; omega)
  · exact (brickworkSwapInterval_length_le _ _ _).trans (by have := i.isLt; omega)

/-- The neighbor of the control on the same side as the target. -/
def nearControl {n : ℕ} (control target : Fin n) (_h : control ≠ target) : Fin n :=
  if hh : control.val < target.val then ⟨control.val + 1, by have := target.isLt; omega⟩
  else ⟨control.val - 1, by have := control.isLt; omega⟩

private theorem nearControl_adjacent {n : ℕ} (control target : Fin n) (h : control ≠ target) :
    control.val + 1 = (nearControl control target h).val ∨ (nearControl control target h).val + 1 = control.val := by
  have hNe : control.val ≠ target.val := fun he => h (Fin.ext he)
  unfold nearControl
  split
  · exact Or.inl rfl
  · apply Or.inr
    change control.val - 1 + 1 = control.val
    omega

private theorem nearControl_ne {n : ℕ} (control target : Fin n) (h : control ≠ target) :
    control ≠ nearControl control target h := by
  intro he
  have he' := congrArg Fin.val he
  rcases nearControl_adjacent _ _ h with hh | hh <;> omega

/-- Move only the target coordinate next to the control and uncompute that
permutation after applying a single neighboring CNOT. -/
def brickworkRouteCNOT {n : ℕ} (control target : Fin n) (h : control ≠ target) : List (Instr n) :=
  let near := nearControl control target h
  let route := brickworkWireSwap target near
  route ++ [.cnot control near (nearControl_ne _ _ h)] ++ route

theorem brickworkRouteCNOT_run {n : ℕ} (control target : Fin n) (h : control ≠ target) (ψ : QState n) :
    runLayer (brickworkRouteCNOT control target h) ψ = (Instr.cnot control target h).apply ψ := by
  let near := nearControl control target h
  let p := Equiv.swap target near
  let g := Instr.cnot control target h
  let route := brickworkWireSwap target near
  have hFixed : p control = control := Equiv.swap_apply_of_ne_of_ne h (nearControl_ne _ _ h)
  have hMove : p target = near := Equiv.swap_apply_left _ _
  have hGate : Steane.embedInstr p.toEmbedding g = Instr.cnot control near (nearControl_ne _ _ h) := by
    change Instr.cnot (p control) (p target) _ = _
    simp only [hFixed, hMove]
  change runLayer (route ++ [Instr.cnot control near (nearControl_ne control target h)] ++ route) ψ = g.apply ψ
  rw [runLayer_append, runLayer_append]
  change runLayer route ((Instr.cnot control near (nearControl_ne control target h)).apply (runLayer route ψ)) =
    g.apply ψ
  simp only [route, brickworkWireSwap_run]
  rw [← hGate, permuteCircuitState_instr, permuteCircuitState_mul]
  have hInv : p * p = 1 := Equiv.swap_mul_self _ _
  rw [hInv, permuteCircuitState_one]

theorem brickworkRouteCNOT_adjacent {n : ℕ} (control target : Fin n) (h : control ≠ target)
    (g : Instr n) (hg : g ∈ brickworkRouteCNOT control target h) : BrickworkAdjacent g := by
  simp only [brickworkRouteCNOT, List.mem_append, List.mem_singleton] at hg
  rcases hg with (hh | rfl) | hh
  · exact brickworkWireSwap_adjacent _ _ _ hh
  · exact nearControl_adjacent _ _ h
  · exact brickworkWireSwap_adjacent _ _ _ hh

theorem brickworkRouteCNOT_length_le {n : ℕ} (control target : Fin n) (h : control ≠ target) :
    (brickworkRouteCNOT control target h).length ≤ 12 * n + 1 := by
  simp only [brickworkRouteCNOT, List.length_append, List.length_cons, List.length_nil]
  have he := brickworkWireSwap_length_le target (nearControl control target h)
  omega

/-- The nearest-row word for one native instruction. -/
def brickworkRouteInstruction {n : ℕ} (g : Instr n) : List (Instr n) :=
  match g with
  | .cnot i j h => brickworkRouteCNOT i j h
  | g => [g]

/-- A native circuit can be recompiled onto the original ordered rows using
adjacent CNOT gates and the same single-wire operations. All SWAPs are undone. -/
def brickworkNearestCircuit {n : ℕ} (c : Layered n) : Layered n :=
  singletonLayers [c.flatten.flatMap brickworkRouteInstruction]

theorem brickworkNearestCircuit_flatten {n : ℕ} (c : Layered n) :
    (brickworkNearestCircuit c).flatten = c.flatten.flatMap brickworkRouteInstruction := by
  simpa only [brickworkNearestCircuit,singletonLayers,List.flatten_cons,List.flatten_nil,List.append_nil,List.flatMap]
    using List.flatMap_singleton' (c.flatten.flatMap brickworkRouteInstruction)

theorem brickworkNearestCircuit_run {n : ℕ} (c : Layered n) (ψ : QState n) :
    runLayered (brickworkNearestCircuit c) ψ = runLayered c ψ := by
  have hGate (g : Instr n) (φ : QState n) : runLayer (brickworkRouteInstruction g) φ = g.apply φ := by
    cases g
    · rfl
    · rfl
    · rfl
    · rfl
    · exact brickworkRouteCNOT_run _ _ _ _
  have hWord (w : List (Instr n)) (φ : QState n) :
      runLayer (w.flatMap brickworkRouteInstruction) φ = runLayer w φ := by
    induction w generalizing φ with
    | nil => rfl
    | cons g w ih =>
      rw [List.flatMap_cons, runLayer_append, hGate, ih]
      rfl
  rw [brickworkNearestCircuit, singletonLayers_run, runLayered_eq_runLayer_flatten c]
  exact hWord c.flatten ψ

theorem brickworkNearestCircuit_adjacency {n : ℕ} (c : Layered n) :
    ∀ l ∈ brickworkNearestCircuit c, ∀ g ∈ l, BrickworkAdjacent g := by
  intro l hl g hg
  unfold brickworkNearestCircuit singletonLayers at hl
  have hFlat : ([c.flatten.flatMap brickworkRouteInstruction] : Layered n).flatten =
      c.flatten.flatMap brickworkRouteInstruction := by simp
  rw [hFlat] at hl
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
  simp only [List.mem_singleton] at hg
  subst g
  obtain ⟨original, _, hj⟩ := List.mem_flatMap.mp hj
  cases original
  · simp [brickworkRouteInstruction] at hj
    subst j
    trivial
  · simp [brickworkRouteInstruction] at hj
    subst j
    trivial
  · simp [brickworkRouteInstruction] at hj
    subst j
    trivial
  · simp [brickworkRouteInstruction] at hj
    subst j
    trivial
  · exact brickworkRouteCNOT_adjacent _ _ _ j hj

theorem brickworkNearestCircuit_numInstr_le {n : ℕ} (c : Layered n) :
    numInstr (brickworkNearestCircuit c) ≤ (12 * n + 1) * numInstr c := by
  have hi (g : Instr n) : (brickworkRouteInstruction g).length ≤ 12 * n + 1 := by
    cases g
    · simp [brickworkRouteInstruction]
    · simp [brickworkRouteInstruction]
    · simp [brickworkRouteInstruction]
    · simp [brickworkRouteInstruction]
    · exact brickworkRouteCNOT_length_le _ _ _
  have hw (w : List (Instr n)) : (w.flatMap brickworkRouteInstruction).length ≤ (12 * n + 1) * w.length := by
    induction w with
    | nil => simp
    | cons g w ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
      exact (Nat.add_le_add (hi g) ih).trans_eq (Nat.add_comm _ _)
  rw [brickworkNearestCircuit, singletonLayers_numInstr]
  simpa only [numInstr, List.map_cons, List.map_nil, List.sum_singleton, List.length_flatten] using hw c.flatten

end QSampVerif
