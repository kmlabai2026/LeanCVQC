import Theorems.Lem_QSampVerif_HonestAuthenticatedSchedule

set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms
open scoped Matrix

/-- A set of one-qubit plus ancillas with their already-reset positions.
Off-register amplitudes are supplied separately, possibly entangled. -/
noncomputable def hadamardSweepAncillas {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (address : I ↪ Fin n) (finished : Finset I) (a : Qubits n) : ℂ :=
  ∏ i, if i ∈ finished then (if a (address i) = false then 1 else 0) else hadamard (a (address i)) false

/-- Reset a genuinely supplied plus ancilla while keeping the arbitrary
coherent state of the remaining registers. -/
theorem logicalHadamardAt_sweep {I Ref : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (address : I ↪ Fin n) (finished : Finset I) (p : I) (hp : p ∉ finished)
    (φ : Qubits n → Ref → ℂ)
    (hφ : ∀ (q : I) (a : Qubits n) (b : Bool) (r : Ref), φ (Function.update a (address q) b) r = φ a r) :
    logicalHadamardAt (address p) (fun a r => hadamardSweepAncillas address finished a * φ a r) =
      fun a r => hadamardSweepAncillas address (insert p finished) a * φ a r := by
  classical
  funext a r
  let f (i : I) (x : Qubits n) : ℂ :=
    if i ∈ finished then (if x (address i) = false then 1 else 0) else hadamard (x (address i)) false
  let off : Finset I := {p}ᶜ
  let other := ∏ i ∈ off, f i a
  have hOff (q : I) (hq : q ∈ off) : q ≠ p := by simpa [off] using hq
  have hl (b : Bool) :
      hadamardSweepAncillas address finished (Function.update a (address p) b) =
        hadamard b false * other := by
    change (∏ i, f i (Function.update a (address p) b)) = _
    rw [Fintype.prod_eq_mul_prod_compl p]
    have hh : f p (Function.update a (address p) b) = hadamard b false := by
      simp only [f, hp, if_false, Function.update_self]
    rw [hh]
    congr 1
    apply Finset.prod_congr rfl
    intro q hq
    have hn : address q ≠ address p := fun e => hOff q hq (address.injective e)
    simp only [f, Function.update_of_ne hn]
  have hr : hadamardSweepAncillas address (insert p finished) a =
      (if a (address p) = false then 1 else 0) * other := by
    unfold hadamardSweepAncillas
    rw [Fintype.prod_eq_mul_prod_compl p, if_pos (Finset.mem_insert_self _ _)]
    congr 1
    apply Finset.prod_congr rfl
    intro q hq
    simp only [Finset.mem_insert, hOff q hq, false_or, f]
  have hSquare (o : Bool) :
      (∑ b, hadamard o b * hadamard b false) = if o = false then 1 else 0 := by
    change (hadamard * hadamard) o false = _
    rw [hadamard_mul_self, Matrix.one_apply]
  simp only [logicalHadamardAt, hl, hr, hφ]
  calc
    _ = (∑ b, hadamard (a (address p)) b * hadamard b false) * other * φ a r := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := by rw [hSquare, mul_assoc]

/-- Any list of distinct plus-ancilla wires is reset by its literal
chronological Hadamard word. -/
theorem logicalHadamardWord_sweep {I Ref : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (address : I ↪ Fin n) (word : List I) (hword : word.Nodup) (finished : Finset I)
    (hd : ∀ q ∈ word, q ∉ finished) (φ : Qubits n → Ref → ℂ)
    (hφ : ∀ (q : I) (a : Qubits n) (b : Bool) (r : Ref), φ (Function.update a (address q) b) r = φ a r) :
    (word.map (fun q => RealInstr.h (address q))).foldl (fun g op => logicalInstruction op g)
        (fun a r => hadamardSweepAncillas address finished a * φ a r) =
      (fun a r => hadamardSweepAncillas address (word.toFinset ∪ finished) a * φ a r) := by
  induction word generalizing finished with
  | nil => simp
  | cons p ps ih =>
    have hp : p ∉ finished := hd p (by simp)
    have hps : ∀ q ∈ ps, q ∉ insert p finished := by
      intro q hq
      simp only [Finset.mem_insert, not_or]
      refine ⟨?_,hd q (by simp [hq])⟩
      intro eq
      subst q
      exact (List.nodup_cons.mp hword).1 hq
    simp only [List.map_cons, List.foldl_cons]
    have hStep : logicalInstruction (.h (address p)) (fun a r => hadamardSweepAncillas address finished a * φ a r) =
        fun a r => hadamardSweepAncillas address (insert p finished) a * φ a r :=
      logicalHadamardAt_sweep address finished p hp φ hφ
    rw [hStep,
      ih (List.nodup_cons.mp hword).2 (insert p finished) hps]
    rw [show ps.toFinset ∪ insert p finished = (p :: ps).toFinset ∪ finished by
      ext x
      simp]

end QSampVerif.TrapCode
