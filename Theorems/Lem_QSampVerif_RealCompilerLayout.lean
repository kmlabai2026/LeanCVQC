import Theorems.Lem_QSampVerif_RealComparator
import Theorems.Lem_QSampVerif_RealBasisReflection
import Theorems.Lem_QSampVerif_TicketWirePreparation
import Theorems.Lem_QSampVerif_TicketIntervals

set_option autoImplicit false

namespace QSampVerif.RealCompilerLayout

open QAlgorithms ReversibleBitGate
open scoped Matrix

/-- The comparator, two logical wires, and the zero and borrowed gate wires. -/
def width (bits : ℕ) : ℕ := 3 * (bits + 1) + 7

def comparator (bits : ℕ) : Fin (3 * (bits + 1) + 3) ↪ Fin (width bits) :=
  Fin.castLEEmb (by unfold width; omega)

def tickets (bits : ℕ) : Fin bits ↪ Fin (width bits) :=
  Fin.castLEEmb (by unfold width; omega)

def data (bits : ℕ) : Fin (width bits) := ⟨3 * (bits + 1) + 3, by unfold width; omega⟩
def phase (bits : ℕ) : Fin (width bits) := ⟨3 * (bits + 1) + 4, by unfold width; omega⟩
def zero (bits : ℕ) : Fin (width bits) := ⟨3 * (bits + 1) + 5, by unfold width; omega⟩
def spare (bits : ℕ) : Fin (width bits) := ⟨3 * (bits + 1) + 6, by unfold width; omega⟩

@[simp] theorem comparator_val (bits : ℕ) (j : Fin (3 * (bits + 1) + 3)) :
    (comparator bits j).val = j.val := rfl
@[simp] theorem ticket_val (bits : ℕ) (j : Fin bits) : (tickets bits j).val = j.val := rfl
@[simp] theorem data_val (bits : ℕ) : (data bits).val = 3 * (bits + 1) + 3 := rfl
@[simp] theorem phase_val (bits : ℕ) : (phase bits).val = 3 * (bits + 1) + 4 := rfl
@[simp] theorem zero_val (bits : ℕ) : (zero bits).val = 3 * (bits + 1) + 5 := rfl
@[simp] theorem spare_val (bits : ℕ) : (spare bits).val = 3 * (bits + 1) + 6 := rfl

@[simp] theorem comparator_ne_data (bits : ℕ) (j : Fin (3 * (bits + 1) + 3)) :
    comparator bits j ≠ data bits := by
  intro h
  have hv := congrArg Fin.val h
  simp only [comparator_val, data_val] at hv
  exact (Nat.ne_of_lt j.isLt) hv

@[simp] theorem comparator_ne_phase (bits : ℕ) (j : Fin (3 * (bits + 1) + 3)) :
    comparator bits j ≠ phase bits := by
  intro h
  have hv := congrArg Fin.val h
  simp only [comparator_val, phase_val] at hv
  omega

@[simp] theorem comparator_ne_zero (bits : ℕ) (j : Fin (3 * (bits + 1) + 3)) :
    comparator bits j ≠ zero bits := by
  intro h
  have hv := congrArg Fin.val h
  simp only [comparator_val, zero_val] at hv
  omega

@[simp] theorem comparator_ne_spare (bits : ℕ) (j : Fin (3 * (bits + 1) + 3)) :
    comparator bits j ≠ spare bits := by
  intro h
  have hv := congrArg Fin.val h
  simp only [comparator_val, spare_val] at hv
  omega

@[simp] theorem data_ne_phase (bits : ℕ) : data bits ≠ phase bits := by
  intro h
  have hv := congrArg Fin.val h
  simp only [data_val, phase_val] at hv
  omega

@[simp] theorem data_ne_zero (bits : ℕ) : data bits ≠ zero bits := by
  intro h
  have hv := congrArg Fin.val h
  simp only [data_val, zero_val] at hv
  omega

@[simp] theorem data_ne_spare (bits : ℕ) : data bits ≠ spare bits := by
  intro h
  have hv := congrArg Fin.val h
  simp only [data_val, spare_val] at hv
  omega

@[simp] theorem phase_ne_zero (bits : ℕ) : phase bits ≠ zero bits := by
  intro h
  have hv := congrArg Fin.val h
  simp only [phase_val, zero_val] at hv
  omega

@[simp] theorem phase_ne_spare (bits : ℕ) : phase bits ≠ spare bits := by
  intro h
  have hv := congrArg Fin.val h
  simp only [phase_val, spare_val] at hv
  omega

@[simp] theorem zero_ne_spare (bits : ℕ) : zero bits ≠ spare bits := by
  intro h
  have hv := congrArg Fin.val h
  simp only [zero_val, spare_val] at hv
  omega

/-- Assign arbitrary data, phase and ticket bits, with all remaining wires set to zero. -/
def basis (bits : ℕ) (d : Bool × Bool) (t : Qubits bits) : Qubits (width bits) :=
  fun j => if h : j.val < bits then t ⟨j.val, h⟩ else
    if j = data bits then d.1 else if j = phase bits then d.2 else false

@[simp] theorem basis_ticket (bits : ℕ) (d : Bool × Bool) (t : Qubits bits) (j : Fin bits) :
    basis bits d t (tickets bits j) = t j := by
  simp [basis, j.isLt]
@[simp] theorem basis_data (bits : ℕ) (d : Bool × Bool) (t : Qubits bits) :
    basis bits d t (data bits) = d.1 := by
  have h : ¬ (data bits).val < bits := by simp only [data_val]; omega
  simp only [basis, dif_neg h, if_true]
@[simp] theorem basis_phase (bits : ℕ) (d : Bool × Bool) (t : Qubits bits) :
    basis bits d t (phase bits) = d.2 := by
  have h : ¬ (phase bits).val < bits := by simp only [phase_val]; omega
  simp only [basis, dif_neg h, if_neg (data_ne_phase bits).symm, if_true]

theorem basis_of_other (bits : ℕ) (d : Bool × Bool) (t : Qubits bits) (j : Fin (width bits))
    (hj : bits ≤ j.val) (hd : j ≠ data bits) (hp : j ≠ phase bits) :
    basis bits d t j = false := by
  simp [basis, Nat.not_lt.mpr hj, hd, hp]

@[simp] theorem basis_zero (bits : ℕ) (d : Bool × Bool) (t : Qubits bits) :
    basis bits d t (zero bits) = false :=
  basis_of_other bits d t _ (by simp only [zero_val]; omega) (data_ne_zero bits).symm
    (phase_ne_zero bits).symm
@[simp] theorem basis_spare (bits : ℕ) (d : Bool × Bool) (t : Qubits bits) :
    basis bits d t (spare bits) = false :=
  basis_of_other bits d t _ (by simp only [spare_val]; omega) (data_ne_spare bits).symm
    (phase_ne_spare bits).symm

theorem basis_clean_comparator (bits : ℕ) (d : Bool × Bool) (t : Qubits bits) (j : ℕ)
    (hj : bits ≤ j) (hRange : j ≤ 3 * (bits + 1) + 2) :
    restrictBasis (comparator bits) (basis bits d t) j = false := by
  rw [restrictBasis, dif_pos (by omega)]
  exact basis_of_other bits d t _ hj (comparator_ne_data bits _) (comparator_ne_phase bits _)

theorem basis_comparator_ticket (bits : ℕ) (d : Bool × Bool) (t : Qubits bits) (j : Fin bits) :
    restrictBasis (comparator bits) (basis bits d t) j.val = t j := by
  rw [restrictBasis, dif_pos (by have := j.isLt; omega)]
  exact basis_ticket bits d t j

theorem basis_ticketNumber (bits : ℕ) (d : Bool × Bool) (t : Qubits bits) :
    ticketNumber (restrictBasis (comparator bits) (basis bits d t)) 0 bits = (ticketEquiv bits t).val := by
  rw [ticketNumber_list_ofFn]
  simp only [Nat.zero_add]
  change thresholdNumber (List.ofFn (fun j : Fin bits => restrictBasis (comparator bits) (basis bits d t) j.val)) =
    (ticketOfBits bits t).val
  rw [ticketOfBits_val]
  congr 2
  funext j
  exact basis_comparator_ticket bits d t j

theorem update_basis_phase (bits : ℕ) (d : Bool × Bool) (t : Qubits bits) (p : Bool) :
    Function.update (basis bits d t) (phase bits) p = basis bits (d.1, p) t := by
  funext j
  by_cases h : j = phase bits
  · subst j
    simp
  · simp [basis, h]

theorem mem_ticketRange (bits : ℕ) (j : Fin (width bits)) :
    j ∈ Set.range (tickets bits) ↔ j.val < bits := by
  constructor
  · rintro ⟨a, rfl⟩
    exact a.isLt
  · intro h
    exact ⟨⟨j.val,h⟩, Fin.ext rfl⟩

theorem data_not_mem_ticketRange (bits : ℕ) : data bits ∉ Set.range (tickets bits) := by
  rw [mem_ticketRange, data_val]
  omega
theorem phase_not_mem_ticketRange (bits : ℕ) : phase bits ∉ Set.range (tickets bits) := by
  rw [mem_ticketRange, phase_val]
  omega

/-- Initialize all spectator workspace, retaining exactly the two logical bits. -/
def spectators (bits : ℕ) : (Bool × Bool) ↪ TicketSpectators (tickets bits) where
  toFun d j := basis bits d (fun _ => false) j.val
  inj' := by
    intro d d' h
    apply Prod.ext
    · have he := congrFun h ⟨data bits, data_not_mem_ticketRange bits⟩
      simpa only [basis_data] using he
    · have he := congrFun h ⟨phase bits, phase_not_mem_ticketRange bits⟩
      simpa only [basis_phase] using he

theorem basis_eq_ticketAssembly (bits : ℕ) (d : Bool × Bool) (t : Qubits bits) :
    basis bits d t = (ticketWireBasisEquiv (tickets bits)).symm (spectators bits d, t) := by
  let e := ticketWireBasisEquiv (tickets bits)
  apply e.injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · funext j
    have hj : ¬ j.val.val < bits := fun h => j.property ((mem_ticketRange bits j.val).mpr h)
    change basis bits d t j.val = basis bits d (fun _ => false) j.val
    simp only [basis, dif_neg hj]
  · funext j
    exact basis_ticket bits d t j

/-- The clean comparator subspace with unconstrained ticket register. -/
noncomputable def basisEmbedding (bits : ℕ) : ((Bool × Bool) × Qubits bits) ↪ Qubits (width bits) where
  toFun p := basis bits p.1 p.2
  inj' := by
    intro p q h
    change basis bits p.1 p.2 = basis bits q.1 q.2 at h
    rw [basis_eq_ticketAssembly, basis_eq_ticketAssembly] at h
    have h' := (ticketWireBasisEquiv (tickets bits)).symm.injective h
    have ht := congrArg (fun x : TicketSpectators (tickets bits) × Qubits bits => x.2) h'
    exact Prod.ext ((spectators bits).injective (congrArg Prod.fst h')) ht

/-- Initialize the ticket, scratch and borrowed wires to zero. -/
noncomputable def initialization (bits : ℕ) : Matrix (Qubits (width bits)) (Bool × Bool) ℝ :=
  (ticketWireInclusion (tickets bits) (fun t => if t = (fun _ => false) then 1 else 0)).submatrix
    id (spectators bits)

theorem initialization_isometry (bits : ℕ) : (initialization bits)ᴴ * initialization bits = 1 :=
  ticketWireInclusion_zero_clean_isometry (tickets bits) (spectators bits)

theorem initialization_apply (bits : ℕ) (x : Qubits (width bits)) (d : Bool × Bool) :
    initialization bits x d = if x = basis bits d (fun _ => false) then 1 else 0 := by
  let e := ticketWireBasisEquiv (tickets bits)
  change (if (e x).1 = spectators bits d then
      if (e x).2 = (fun _ => false) then (1 : ℝ) else 0 else 0) = _
  rw [← ite_and]
  congr 1
  apply propext
  constructor
  · rintro ⟨hs, ht⟩
    rw [basis_eq_ticketAssembly]
    change x = e.symm (spectators bits d, fun _ => false)
    apply e.injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext hs ht
  · intro h
    rw [basis_eq_ticketAssembly] at h
    have he := congrArg e h
    rw [Equiv.apply_symm_apply] at he
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

/-- Include the clean comparator workspace with arbitrary data, phase, and ticket amplitudes. -/
noncomputable def cleanInclusion (bits : ℕ) :
    Matrix (Qubits (width bits)) ((Bool × Bool) × Qubits bits) ℝ :=
  (1 : Matrix (Qubits (width bits)) (Qubits (width bits)) ℝ).submatrix id (basisEmbedding bits)

@[simp] theorem cleanInclusion_apply (bits : ℕ) (x : Qubits (width bits))
    (p : (Bool × Bool) × Qubits bits) :
    cleanInclusion bits x p = if x = basis bits p.1 p.2 then 1 else 0 := Matrix.one_apply

/-- The tested pattern is zero on every ticket wire. -/
def zeroPattern (bits : ℕ) : List (Fin (width bits) × Bool) :=
  (List.finRange bits).map (fun j => (tickets bits j, false))

@[simp] theorem zeroPattern_length (bits : ℕ) : (zeroPattern bits).length = bits := by
  simp [zeroPattern]

/-- Reuse the comparator workspace from index `bits + 1` through index `2 * bits + 1`. -/
def reflectionFlags (bits : ℕ) : Fin ((zeroPattern bits).length + 1) ↪ Fin (width bits) where
  toFun j := ⟨bits + 1 + j.val, by have hj := j.isLt; simp only [zeroPattern_length] at hj; unfold width; omega⟩
  inj' := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

@[simp] theorem reflectionFlags_val (bits : ℕ) (j : Fin ((zeroPattern bits).length + 1)) :
    (reflectionFlags bits j).val = bits + 1 + j.val := rfl

private theorem flag_bound (bits : ℕ) (j : Fin ((zeroPattern bits).length + 1)) :
    (reflectionFlags bits j).val ≤ 2 * bits + 1 := by
  have hj := j.isLt
  simp only [zeroPattern_length] at hj
  simp only [reflectionFlags_val]
  omega

private theorem flag_ne_zero (bits : ℕ) (j : Fin ((zeroPattern bits).length + 1)) :
    reflectionFlags bits j ≠ zero bits := by
  intro h
  have hv := congrArg Fin.val h
  have hBound := flag_bound bits j
  simp only [zero_val] at hv
  omega

private theorem flag_ne_spare (bits : ℕ) (j : Fin ((zeroPattern bits).length + 1)) :
    reflectionFlags bits j ≠ spare bits := by
  intro h
  have hv := congrArg Fin.val h
  have hBound := flag_bound bits j
  simp only [spare_val] at hv
  omega

private theorem zeroPattern_mem (bits : ℕ) (p : Fin (width bits) × Bool) (hp : p ∈ zeroPattern bits) :
    ∃ j : Fin bits, p = (tickets bits j, false) := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
  exact ⟨j, rfl⟩

private theorem pattern_ne_zero (bits : ℕ) (p : Fin (width bits) × Bool) (hp : p ∈ zeroPattern bits) :
    p.1 ≠ zero bits := by
  obtain ⟨j, rfl⟩ := zeroPattern_mem bits p hp
  intro h
  have hv := congrArg Fin.val h
  simp only [ticket_val, zero_val] at hv
  omega

private theorem pattern_ne_spare (bits : ℕ) (p : Fin (width bits) × Bool) (hp : p ∈ zeroPattern bits) :
    p.1 ≠ spare bits := by
  obtain ⟨j, rfl⟩ := zeroPattern_mem bits p hp
  intro h
  have hv := congrArg Fin.val h
  simp only [ticket_val, spare_val] at hv
  omega

private theorem pattern_ne_flag (bits : ℕ) (p : Fin (width bits) × Bool) (hp : p ∈ zeroPattern bits)
    (f : Fin ((zeroPattern bits).length + 1)) : p.1 ≠ reflectionFlags bits f := by
  obtain ⟨j, rfl⟩ := zeroPattern_mem bits p hp
  intro h
  have hv := congrArg Fin.val h
  simp only [ticket_val, reflectionFlags_val] at hv
  omega

private theorem basis_flags (bits : ℕ) (d : Bool × Bool) (t : Qubits bits)
    (j : Fin ((zeroPattern bits).length + 1)) : basis bits d t (reflectionFlags bits j) = false := by
  have hBound := flag_bound bits j
  apply basis_of_other
  · simp only [reflectionFlags_val]
    omega
  · intro h
    have hv := congrArg Fin.val h
    simp only [data_val] at hv
    omega
  · intro h
    have hv := congrArg Fin.val h
    simp only [phase_val] at hv
    omega

private theorem basis_matches_zeroPattern (bits : ℕ) (d : Bool × Bool) (t : Qubits bits) :
    ((zeroPattern bits).all fun p => basis bits d t p.1 == p.2) = true ↔
      t = (fun _ => false) := by
  simp only [List.all_eq_true, beq_iff_eq]
  constructor
  · intro h
    funext j
    have hj : (tickets bits j, false) ∈ zeroPattern bits :=
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
    simpa only [basis_ticket] using h _ hj
  · rintro rfl p hp
    obtain ⟨j, rfl⟩ := zeroPattern_mem bits p hp
    simp

/-- Test zero tickets with the same clean workspace throughout the compiler. -/
def reflectionWord (bits : ℕ) : List (RealInstr (width bits)) :=
  RealInstr.basisReflectionWord (zeroPattern bits) (reflectionFlags bits) (zero bits) (spare bits)

theorem reflectionWord_length (bits : ℕ) : (reflectionWord bits).length ≤ 126 * bits + 92 := by
  simpa only [reflectionWord, zeroPattern_length] using
    RealInstr.basisReflectionWord_length (zeroPattern bits) (reflectionFlags bits) (zero bits) (spare bits)

theorem reflectionWord_distinct (bits : ℕ) : ∀ g ∈ reflectionWord bits, g.DistinctWires :=
  RealInstr.basisReflectionWord_distinct _ _ _ _ (zero_ne_spare bits) (flag_ne_zero bits) (flag_ne_spare bits)
    (pattern_ne_zero bits) (pattern_ne_spare bits) (pattern_ne_flag bits)

/-- On the invariant clean workspace, the reflection flips exactly the zero-ticket amplitudes. -/
theorem reflectionWord_matrix_column (bits : ℕ) (x : Qubits (width bits))
    (d : Bool × Bool) (t : Qubits bits) :
    RealInstr.wordMatrix (reflectionWord bits) x (basis bits d t) =
      if x = basis bits d t then (if t = (fun _ => false) then -1 else 1) else 0 := by
  rw [reflectionWord, RealInstr.basisReflectionWord_matrix_column _ _ _ _ (zero_ne_spare bits)
    (flag_ne_zero bits) (flag_ne_spare bits) (pattern_ne_zero bits) (pattern_ne_spare bits)
    (pattern_ne_flag bits) x (basis bits d t) (basis_zero bits d t) (basis_flags bits d t)]
  simp only [basis_matches_zeroPattern bits d t]

/-- Initialize the tickets within the clean comparator subspace. -/
def cleanTicketInitialization (bits : ℕ) : Matrix ((Bool × Bool) × Qubits bits) (Bool × Bool) ℝ :=
  ticketInclusion (fun t => if t = (fun _ => false) then 1 else 0)

@[simp] theorem cleanTicketInitialization_apply (bits : ℕ) (p : (Bool × Bool) × Qubits bits)
    (d : Bool × Bool) :
    cleanTicketInitialization bits p d = if p = (d, fun _ => false) then 1 else 0 := by
  change (if p.1 = d then if p.2 = (fun _ => false) then (1 : ℝ) else 0 else 0) = _
  simp only [Prod.ext_iff, ← ite_and]

theorem cleanTicketInitialization_isometry (bits : ℕ) :
    (cleanTicketInitialization bits)ᴴ * cleanTicketInitialization bits = 1 := by
  apply ticketInclusion_conjTranspose_mul_self
  simp only [ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0), Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem cleanInclusion_isometry (bits : ℕ) :
    (cleanInclusion bits)ᴴ * cleanInclusion bits = 1 := by
  unfold cleanInclusion
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
  change
    (1 : Matrix (Qubits (width bits)) (Qubits (width bits)) ℝ).submatrix (basisEmbedding bits) (Equiv.refl _) *
    (1 : Matrix (Qubits (width bits)) (Qubits (width bits)) ℝ).submatrix (Equiv.refl _) (basisEmbedding bits) = _
  rw [Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.submatrix_one_embedding]

theorem cleanInclusion_mul_cleanTicketInitialization (bits : ℕ) :
    cleanInclusion bits * cleanTicketInitialization bits = initialization bits := by
  ext x d
  rw [Matrix.mul_apply, initialization_apply]
  simp only [cleanTicketInitialization_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, cleanInclusion_apply]

/-- The zero-ticket projector inside the clean comparator subspace. -/
theorem cleanTicketInitialization_mul_adj (bits : ℕ) :
    cleanTicketInitialization bits * (cleanTicketInitialization bits)ᴴ =
      Matrix.diagonal (fun p : (Bool × Bool) × Qubits bits => if p.2 = (fun _ => false) then 1 else 0) := by
  ext p q
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.diagonal_apply, cleanTicketInitialization_apply]
  by_cases hp : p.2 = (fun _ => false)
  · have he (d : Bool × Bool) : p = (d, fun _ => false) ↔ p.1 = d := by simp [Prod.ext_iff, hp]
    simp only [he, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hp]
    have hq : q = (p.1, fun _ => false) ↔ p = q := by
      rw [← hp]
      exact eq_comm
    simp only [hq]
  · have he (d : Bool × Bool) : p ≠ (d, fun _ => false) := fun h => hp (congrArg Prod.snd h)
    simp [he, hp]

theorem reflectionWord_mul_cleanInclusion (bits : ℕ) :
    let J := cleanTicketInitialization bits
    RealInstr.wordMatrix (reflectionWord bits) * cleanInclusion bits =
      cleanInclusion bits * (1 - (2 : ℝ) • (J * Jᴴ)) := by
  dsimp only
  rw [cleanTicketInitialization_mul_adj, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
  ext x p
  rw [Matrix.mul_apply]
  simp only [cleanInclusion_apply, Matrix.sub_apply, Matrix.smul_apply, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, reflectionWord_matrix_column,
    Matrix.mul_diagonal, cleanInclusion_apply]
  by_cases hx : x = basis bits p.1 p.2
  · by_cases ht : p.2 = (fun _ => false) <;> norm_num [hx, ht]
  · simp [hx]

private def minusFlag (bits : ℕ) : Fin 1 ↪ Fin (width bits) where
  toFun _ := reflectionFlags bits 0
  inj' := by intro i j _; exact Subsingleton.elim i j

/-- The empty-pattern phase supplies the global negative sign of the amplifier. -/
def minusWord (bits : ℕ) : List (RealInstr (width bits)) :=
  RealInstr.basisReflectionWord [] (minusFlag bits) (zero bits) (spare bits)

theorem minusWord_length (bits : ℕ) : (minusWord bits).length ≤ 92 := by
  simpa only [minusWord, List.length_nil, Nat.mul_zero, Nat.zero_add] using
    RealInstr.basisReflectionWord_length [] (minusFlag bits) (zero bits) (spare bits)

theorem minusWord_distinct (bits : ℕ) : ∀ g ∈ minusWord bits, g.DistinctWires :=
  RealInstr.basisReflectionWord_distinct _ _ _ _ (zero_ne_spare bits) (fun _ => flag_ne_zero bits 0)
    (fun _ => flag_ne_spare bits 0) (by simp) (by simp) (by simp)

theorem minusWord_matrix_column (bits : ℕ) (x : Qubits (width bits))
    (d : Bool × Bool) (t : Qubits bits) :
    RealInstr.wordMatrix (minusWord bits) x (basis bits d t) =
      if x = basis bits d t then -1 else 0 := by
  unfold minusWord
  rw [RealInstr.basisReflectionWord_matrix_column [] (minusFlag bits) _ _ (zero_ne_spare bits)
    (fun _ => flag_ne_zero bits 0) (fun _ => flag_ne_spare bits 0) (by simp) (by simp) (by simp)
    x (basis bits d t) (basis_zero bits d t) (fun _ => basis_flags bits d t 0)]
  rfl

theorem minusWord_mul_cleanInclusion (bits : ℕ) :
    RealInstr.wordMatrix (minusWord bits) * cleanInclusion bits = -cleanInclusion bits := by
  ext x p
  rw [Matrix.mul_apply]
  simp only [cleanInclusion_apply, Matrix.neg_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, minusWord_matrix_column]
  split <;> simp_all

end QSampVerif.RealCompilerLayout
