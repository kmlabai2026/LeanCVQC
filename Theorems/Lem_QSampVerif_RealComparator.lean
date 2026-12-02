import Definitions.QSampVerif_ReversibleComparison
import Theorems.Lem_QSampVerif_RealExactGadgets

set_option autoImplicit false

namespace QSampVerif.ReversibleBitGate

open QAlgorithms

/-- Restrict a basis assignment to the logical wires of the reversible program. -/
def restrictBasis {m n : ℕ} (w : Fin m ↪ Fin n) (x : Qubits n) (j : ℕ) : Bool :=
  if h : j < m then x (w ⟨j, h⟩) else false

private def placedWire {m n : ℕ} (w : Fin m ↪ Fin n) (zero : Fin n) (j : ℕ) : Fin n :=
  if h : j < m then w ⟨j, h⟩ else zero

/-- Place all logical wires in the quantum workspace and use two additional wires
for the exact X gadget. Only the first of the two additional wires must be zero. -/
def toRealWord {m n : ℕ} (w : Fin m ↪ Fin n) (zero spare : Fin n) :
    ReversibleBitGate → List (RealInstr n)
  | .flip t => RealInstr.xWord (placedWire w zero t) zero spare
  | .toffoli i j t =>
    RealInstr.ccxWord (placedWire w zero i) (placedWire w zero j) (placedWire w zero t)

private def applyPlaced {m n : ℕ} (w : Fin m ↪ Fin n) (zero : Fin n)
    (g : ReversibleBitGate) (x : Qubits n) : Qubits n :=
  let wire := placedWire w zero
  match g with
  | .flip t => Function.update x (wire t) (!x (wire t))
  | .toffoli i j t => Function.update x (wire t)
    (xor (x (wire t)) (x (wire i) && x (wire j)))

private theorem placed_ne {m n : ℕ} (w : Fin m ↪ Fin n) (zero : Fin n)
    {i j : ℕ} (hi : i < m) (hj : j < m) (hne : i ≠ j) :
    placedWire w zero i ≠ placedWire w zero j := by
  simp only [placedWire, dif_pos hi, dif_pos hj]
  exact fun h => hne (congrArg Fin.val (w.injective h))

private theorem placed_outside {m n : ℕ} (w : Fin m ↪ Fin n) (zero a : Fin n)
    (ha : ∀ i, w i ≠ a) {i : ℕ} (hi : i < m) : placedWire w zero i ≠ a := by
  simpa [placedWire, hi] using ha ⟨i, hi⟩

private theorem applyPlaced_zero {m n : ℕ} (w : Fin m ↪ Fin n) (zero : Fin n)
    (hZero : ∀ i, w i ≠ zero) (g : ReversibleBitGate) (hG : ∀ i ∈ g.wires, i < m)
    (x : Qubits n) : applyPlaced w zero g x zero = x zero := by
  cases g with
  | flip t =>
    exact Function.update_of_ne (placed_outside w zero zero hZero (hG t (by simp [wires]))).symm _ _
  | toffoli i j t =>
    exact Function.update_of_ne (placed_outside w zero zero hZero (hG t (by simp [wires]))).symm _ _

private theorem restrictBasis_update {m n : ℕ} (w : Fin m ↪ Fin n) (zero : Fin n)
    (t : ℕ) (ht : t < m) (x : Qubits n) (b : Bool) :
    restrictBasis w (Function.update x (placedWire w zero t) b) =
      Function.update (restrictBasis w x) t b := by
  funext j
  by_cases hj : j = t
  · subst j
    simp [placedWire, restrictBasis, ht]
  · by_cases hjb : j < m
    · have hNe := placed_ne w zero hjb ht hj
      simp only [placedWire, dif_pos hjb, dif_pos ht] at hNe
      simp [restrictBasis, placedWire, hj, ht, hjb, hNe]
    · simp [restrictBasis, hj, hjb]

private theorem applyPlaced_restrict {m n : ℕ} (w : Fin m ↪ Fin n) (zero : Fin n)
    (g : ReversibleBitGate) (hG : ∀ i ∈ g.wires, i < m) (x : Qubits n) :
    restrictBasis w (applyPlaced w zero g x) = g.apply (restrictBasis w x) := by
  cases g with
  | flip t =>
    have ht := hG t (by simp [wires])
    simp only [applyPlaced, apply, restrictBasis_update _ _ t ht]
    simp [placedWire, restrictBasis, ht]
  | toffoli i j t =>
    have hi := hG i (by simp [wires])
    have hj := hG j (by simp [wires])
    have ht := hG t (by simp [wires])
    simp only [applyPlaced, apply, restrictBasis_update _ _ t ht]
    simp [placedWire, restrictBasis, hi, hj, ht]

private theorem toRealWord_eval {m n : ℕ} (w : Fin m ↪ Fin n) (zero spare : Fin n)
    (hz : ∀ i, w i ≠ zero) (ha : ∀ i, w i ≠ spare) (hza : zero ≠ spare)
    (g : ReversibleBitGate) (hG : ∀ i ∈ g.wires, i < m) (hValid : g.Valid)
    (ψ : Qubits n → ℝ) (x : Qubits n) (hx : x zero = false) :
    RealInstr.evalWord (toRealWord w zero spare g) ψ x = ψ (applyPlaced w zero g x) := by
  cases g with
  | flip t =>
    have ht := hG t (by simp [wires])
    rw [toRealWord, RealInstr.xWord_apply _ _ _
      (placed_outside w zero zero hz ht) (placed_outside w zero spare ha ht) hza]
    cases hb : x (placedWire w zero t) <;> simp [applyPlaced, hx, hb]
  | toffoli i j t =>
    have hi := hG i (by simp [wires])
    have hj := hG j (by simp [wires])
    have ht := hG t (by simp [wires])
    obtain ⟨_, hit, hjt⟩ := hValid
    rw [toRealWord, RealInstr.ccxWord_apply _ _ _ (placed_ne w zero hi ht hit) (placed_ne w zero hj ht hjt)]
    rfl

/-- Run the reversible program as a basis permutation on the quantum register. -/
def runPlaced {m n : ℕ} (w : Fin m ↪ Fin n) (zero : Fin n)
    (gates : List ReversibleBitGate) (x : Qubits n) : Qubits n :=
  gates.foldl (fun current g => applyPlaced w zero g current) x

/-- Translate a reversible program to H and CCZ without adding per-gate workspace. -/
def compileReal {m n : ℕ} (w : Fin m ↪ Fin n) (zero spare : Fin n)
    (gates : List ReversibleBitGate) : List (RealInstr n) :=
  gates.flatMap (toRealWord w zero spare)

private theorem runPlaced_zero {m n : ℕ} (w : Fin m ↪ Fin n) (zero : Fin n)
    (hz : ∀ i, w i ≠ zero) (gates : List ReversibleBitGate)
    (hRange : ∀ g ∈ gates, ∀ i ∈ g.wires, i < m) (x : Qubits n) :
    runPlaced w zero gates x zero = x zero := by
  induction gates generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change runPlaced w zero gs (applyPlaced w zero g x) zero = x zero
    rw [ih (fun k hk => hRange k (List.mem_cons_of_mem _ hk))]
    exact applyPlaced_zero w zero hz g (hRange g (List.mem_cons_self)) x

theorem runPlaced_restrict {m n : ℕ} (w : Fin m ↪ Fin n) (zero : Fin n)
    (gates : List ReversibleBitGate) (hRange : ∀ g ∈ gates, ∀ i ∈ g.wires, i < m) (x : Qubits n) :
    restrictBasis w (runPlaced w zero gates x) = run gates (restrictBasis w x) := by
  induction gates generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change restrictBasis w (runPlaced w zero gs (applyPlaced w zero g x)) =
      run gs (g.apply (restrictBasis w x))
    rw [ih (fun k hk => hRange k (List.mem_cons_of_mem _ hk)),
      applyPlaced_restrict w zero g (hRange g (List.mem_cons_self))]

/-- A compiled word acts by pullback along the inverse basis program, for every basis
assignment where the extra ancilla wire is zero. -/
theorem compileReal_eval {m n : ℕ} (w : Fin m ↪ Fin n) (zero spare : Fin n)
    (hz : ∀ i, w i ≠ zero) (ha : ∀ i, w i ≠ spare) (hza : zero ≠ spare)
    (gates : List ReversibleBitGate) (hRange : ∀ g ∈ gates, ∀ i ∈ g.wires, i < m)
    (hValid : ∀ g ∈ gates, g.Valid) (ψ : Qubits n → ℝ) (x : Qubits n) (hx : x zero = false) :
    RealInstr.evalWord (compileReal w zero spare gates) ψ x =
      ψ (runPlaced w zero gates.reverse x) := by
  induction gates generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    have hTailRange (k : ReversibleBitGate) (hk : k ∈ gs) := hRange k (List.mem_cons_of_mem _ hk)
    have hTailValid (k : ReversibleBitGate) (hk : k ∈ gs) := hValid k (List.mem_cons_of_mem _ hk)
    simp only [compileReal, List.flatMap_cons, RealInstr.evalWord_append, List.reverse_cons]
    rw [← compileReal, ih hTailRange hTailValid]
    rw [toRealWord_eval w zero spare hz ha hza g (hRange g (List.mem_cons_self))
      (hValid g (List.mem_cons_self))]
    · simp [runPlaced, List.foldl_append]
    · rw [runPlaced_zero w zero hz gs.reverse (fun k hk => hTailRange k (List.mem_reverse.mp hk)), hx]

theorem compileReal_length {m n : ℕ} (w : Fin m ↪ Fin n) (zero spare : Fin n)
    (gates : List ReversibleBitGate) : (compileReal w zero spare gates).length ≤ 30 * gates.length := by
  induction gates with
  | nil => rfl
  | cons g gs ih =>
    have hLocal : (toRealWord w zero spare g).length ≤ 30 := by
      cases g <;> simp only [toRealWord, RealInstr.xWord_length, RealInstr.ccxWord_length] <;> decide
    change (toRealWord w zero spare g ++ compileReal w zero spare gs).length ≤ 30 * (gs.length + 1)
    rw [List.length_append]
    omega

theorem compileReal_distinct {m n : ℕ} (w : Fin m ↪ Fin n) (zero spare : Fin n)
    (hz : ∀ i, w i ≠ zero) (ha : ∀ i, w i ≠ spare) (hza : zero ≠ spare)
    (gates : List ReversibleBitGate) (hRange : ∀ g ∈ gates, ∀ i ∈ g.wires, i < m)
    (hValid : ∀ g ∈ gates, g.Valid) : ∀ q ∈ compileReal w zero spare gates, q.DistinctWires := by
  intro q hq
  obtain ⟨g, hg, hq⟩ := List.mem_flatMap.mp hq
  have hG := hRange g hg
  have hV := hValid g hg
  cases g with
  | flip t =>
    have ht := hG t (by simp [wires])
    exact RealInstr.xWord_distinct _ _ _ (placed_outside w zero zero hz ht)
      (placed_outside w zero spare ha ht) hza q hq
  | toffoli i j t =>
    have hi := hG i (by simp [wires])
    have hj := hG j (by simp [wires])
    have ht := hG t (by simp [wires])
    obtain ⟨hij, hit, hjt⟩ := hV
    exact RealInstr.ccxWord_distinct _ _ _ (placed_ne w zero hi hj hij)
      (placed_ne w zero hi ht hit) (placed_ne w zero hj ht hjt) q hq

private theorem applyPlaced_involutive {m n : ℕ} (w : Fin m ↪ Fin n) (zero : Fin n)
    (g : ReversibleBitGate) (hG : ∀ i ∈ g.wires, i < m) (hValid : g.Valid) :
    Function.Involutive (applyPlaced w zero g) := by
  intro x
  funext a
  cases g with
  | flip t =>
    by_cases h : a = placedWire w zero t
    · subst a
      simp [applyPlaced]
    · simp [applyPlaced]
  | toffoli i j t =>
    obtain ⟨_, hi, hj⟩ := hValid
    have hI := placed_ne w zero (hG i (by simp [wires])) (hG t (by simp [wires])) hi
    have hJ := placed_ne w zero (hG j (by simp [wires])) (hG t (by simp [wires])) hj
    by_cases h : a = placedWire w zero t
    · subst a
      simp only [applyPlaced, Function.update_self, Function.update_of_ne hI, Function.update_of_ne hJ]
      cases x (placedWire w zero t) <;> cases (x (placedWire w zero i) && x (placedWire w zero j)) <;> rfl
    · simp [applyPlaced, h]

theorem runPlaced_reverse_after {m n : ℕ} (w : Fin m ↪ Fin n) (zero : Fin n)
    (gates : List ReversibleBitGate) (hRange : ∀ g ∈ gates, ∀ i ∈ g.wires, i < m)
    (hValid : ∀ g ∈ gates, g.Valid) (x : Qubits n) :
    runPlaced w zero gates.reverse (runPlaced w zero gates x) = x := by
  induction gates generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons]
    change List.foldl (fun s k => applyPlaced w zero k s) (runPlaced w zero (g :: gs) x)
      (gs.reverse ++ [g]) = x
    rw [List.foldl_append]
    change applyPlaced w zero g (runPlaced w zero gs.reverse (runPlaced w zero gs (applyPlaced w zero g x))) = x
    rw [ih (fun k hk => hRange k (List.mem_cons_of_mem _ hk)) (fun k hk => hValid k (List.mem_cons_of_mem _ hk))]
    exact applyPlaced_involutive w zero g (hRange g (List.mem_cons_self)) (hValid g (List.mem_cons_self)) x

theorem runPlaced_outside {m n : ℕ} (w : Fin m ↪ Fin n) (zero a : Fin n)
    (ha : ∀ i, w i ≠ a) (gates : List ReversibleBitGate)
    (hRange : ∀ g ∈ gates, ∀ i ∈ g.wires, i < m) (x : Qubits n) :
    runPlaced w zero gates x a = x a := by
  induction gates generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change runPlaced w zero gs (applyPlaced w zero g x) a = x a
    rw [ih (fun k hk => hRange k (List.mem_cons_of_mem _ hk))]
    cases g with
    | flip t =>
      exact Function.update_of_ne (placed_outside w zero a ha (hRange _ (List.mem_cons_self) t (by simp [wires]))).symm _ _
    | toffoli i j t =>
      exact Function.update_of_ne (placed_outside w zero a ha (hRange _ (List.mem_cons_self) t (by simp [wires]))).symm _ _

private theorem runPlaced_update_outside {m n : ℕ} (w : Fin m ↪ Fin n) (zero a : Fin n)
    (ha : ∀ i, w i ≠ a) (gates : List ReversibleBitGate)
    (hRange : ∀ g ∈ gates, ∀ i ∈ g.wires, i < m) (x : Qubits n) (b : Bool) :
    runPlaced w zero gates (Function.update x a b) = Function.update (runPlaced w zero gates x) a b := by
  induction gates generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change runPlaced w zero gs (applyPlaced w zero g (Function.update x a b)) =
      Function.update (runPlaced w zero gs (applyPlaced w zero g x)) a b
    have hG := hRange g (List.mem_cons_self)
    have hSwitch : applyPlaced w zero g (Function.update x a b) =
        Function.update (applyPlaced w zero g x) a b := by
      cases g with
      | flip t =>
        have h := placed_outside w zero a ha (hG t (by simp [wires]))
        simp only [applyPlaced, Function.update_of_ne h]
        exact Function.update_comm h.symm _ _ _
      | toffoli i j t =>
        have hi := placed_outside w zero a ha (hG i (by simp [wires]))
        have hj := placed_outside w zero a ha (hG j (by simp [wires]))
        have ht := placed_outside w zero a ha (hG t (by simp [wires]))
        simp only [applyPlaced, Function.update_of_ne hi, Function.update_of_ne hj, Function.update_of_ne ht]
        exact Function.update_comm ht.symm _ _ _
    rw [hSwitch, ih (fun k hk => hRange k (List.mem_cons_of_mem _ hk))]

/-- Computing a Boolean flag, acting on an external data wire, and uncomputing all the
scratch has the exact signed basis action of the middle word with the flag computed.
The middle word is specified on the subspace where the borrowed X ancilla is zero. -/
theorem compileReal_act_uncompute {m n : ℕ} (w : Fin m ↪ Fin n) (zero spare data : Fin n)
    (hz : ∀ i, w i ≠ zero) (ha : ∀ i, w i ≠ spare) (hza : zero ≠ spare)
    (hd : ∀ i, w i ≠ data) (hdz : data ≠ zero)
    (gates : List ReversibleBitGate) (hRange : ∀ g ∈ gates, ∀ i ∈ g.wires, i < m)
    (hValid : ∀ g ∈ gates, g.Valid) (action : List (RealInstr n))
    (phase : Qubits n → ℝ) (bit : Qubits n → Bool)
    (hAction : ∀ (φ : Qubits n → ℝ) (y : Qubits n), y zero = false →
      RealInstr.evalWord action φ y = phase y * φ (Function.update y data (bit y)))
    (ψ : Qubits n → ℝ) (x : Qubits n) (hx : x zero = false) :
    let y := runPlaced w zero gates x
    RealInstr.evalWord
      (compileReal w zero spare gates ++ action ++ compileReal w zero spare gates.reverse) ψ x =
        phase y * ψ (Function.update x data (bit y)) := by
  dsimp only
  have hY : runPlaced w zero gates x zero = false := (runPlaced_zero w zero hz gates hRange x).trans hx
  simp only [RealInstr.evalWord_append]
  rw [compileReal_eval w zero spare hz ha hza gates.reverse
    (fun g hg => hRange g (List.mem_reverse.mp hg)) (fun g hg => hValid g (List.mem_reverse.mp hg)) _ _ hx,
    List.reverse_reverse, hAction _ _ hY]
  rw [compileReal_eval w zero spare hz ha hza gates hRange hValid]
  · rw [runPlaced_update_outside w zero data hd gates.reverse
      (fun g hg => hRange g (List.mem_reverse.mp hg)), runPlaced_reverse_after w zero gates hRange hValid]
  · simpa only [Function.update_of_ne hdz.symm] using hY

/-- The two comparisons expose exactly the half-open interval predicate as a flag on
the placed register, including arbitrary untouched qubits outside the placement. -/
theorem runPlaced_intervalFlag {n : ℕ} (width : ℕ) (lower upper : List Bool)
    (w : Fin (3 * width + 3) ↪ Fin n) (zero : Fin n) (x : Qubits n)
    (hLower : lower.length = width) (hUpper : upper.length = width)
    (hClean : ∀ j, width ≤ j → j ≤ 3 * width + 2 → restrictBasis w x j = false) :
    let flag : Fin (3 * width + 3) := ⟨3 * width + 2, by omega⟩
    runPlaced w zero (intervalFlagGates width lower upper) x (w flag) =
      decide (thresholdNumber lower ≤ ticketNumber (restrictBasis w x) 0 width ∧
        ticketNumber (restrictBasis w x) 0 width < thresholdNumber upper) := by
  dsimp only
  have hRange (g : ReversibleBitGate) (hg : g ∈ intervalFlagGates width lower upper)
      (i : ℕ) (hi : i ∈ g.wires) : i < 3 * width + 3 := by
    have := intervalFlagGates_wires width lower upper hLower.le hUpper.le g hg i hi
    omega
  have hRestrict := congrFun (runPlaced_restrict w zero (intervalFlagGates width lower upper) hRange x)
    (3 * width + 2)
  change restrictBasis w (runPlaced w zero (intervalFlagGates width lower upper) x) (3 * width + 2) = _
    at hRestrict
  rw [restrictBasis, dif_pos (by omega)] at hRestrict
  exact hRestrict.trans (intervalFlagGates_result width lower upper (restrictBasis w x) hLower hUpper hClean)

end QSampVerif.ReversibleBitGate
