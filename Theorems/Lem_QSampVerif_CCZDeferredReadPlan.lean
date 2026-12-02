import Theorems.Lem_QSampVerif_CCZUseFreshTwirl
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open scoped Matrix Classical

universe u

/-- A fixed raw trajectory of an adaptive ciphertext circuit. A round appends
its newly consumed packet to the quantum coordinates that remain live. The
continuation, which may be chosen separately for every original raw view,
can act on all surviving registers and the prover's private workspace. -/
inductive DeferredReadPlan (Final : Type u) : Type u → Type (u + 1)
  | done {A : Type u} (terminal : Matrix Final A ℂ) : DeferredReadPlan Final A
  | read {W A C : Type u} [Fintype W] [Fintype A]
      (step : Matrix (W × A) C ℂ) (effect : W → ℂ) (rest : DeferredReadPlan Final A) :
      DeferredReadPlan Final C

namespace DeferredReadPlan

variable {Final C : Type u}

/-- All measured packet bases, in their actual public ordering. -/
def Measured : {C : Type u} → DeferredReadPlan Final C → Type u
  | _, .done _ => PUnit
  | _, @read _ W _ _ _ _ _ _ rest => W × rest.Measured

noncomputable instance measuredFintype : {C : Type u} → (P : DeferredReadPlan Final C) → Fintype P.Measured
  | _, .done _ => inferInstanceAs (Fintype PUnit)
  | _, @read _ W _ _ _ _ _ _ rest =>
    letI : Fintype rest.Measured := measuredFintype rest
    inferInstanceAs (Fintype (W × rest.Measured))

/-- Execute the quantum operations in chronological order, keeping earlier
measured registers outside the support of every later operation. -/
noncomputable def deferred : {C : Type u} → (P : DeferredReadPlan Final C) → Matrix (P.Measured × Final) C ℂ
  | _, .done K => Matrix.of fun x a => K x.2 a
  | _, @read _ _ A _ _ _ M _ P => Matrix.of fun x c => ∑ a : A, P.deferred (x.1.2,x.2) a * M (x.1.1,a) c

/-- The product effect for one actual raw trajectory. -/
noncomputable def readEffect : {C : Type u} → (P : DeferredReadPlan Final C) → P.Measured → ℂ
  | _, .done _ => fun _ => 1
  | _, @read _ W _ _ _ _ _ e P => fun (x : W × P.Measured) => e x.1 * P.readEffect x.2

/-- Execute each actual read before the selected continuation. -/
noncomputable def chronological : {C : Type u} → DeferredReadPlan Final C → Matrix Final C ℂ
  | _, .done K => K
  | _, @read _ W A _ _ _ M e P => Matrix.of fun x c =>
    ∑ a : A, P.chronological x a * (∑ w : W, e w * M (w,a) c)

/-- Product-effect contraction at the end is the complete actual fixed-view
quantum operation in which each read happens before the next operation. The
matrix identity holds even on coherent inputs entangled across all surviving
coordinates. -/
theorem apply_readEffect_deferred (P : DeferredReadPlan Final C) (x : Final) (c : C) :
    (∑ w : P.Measured, P.readEffect w * P.deferred (w,x) c) = P.chronological x c := by
  induction P with
  | done K =>
    change (∑ _ : PUnit.{u+1}, 1 * K x c) = K x c
    simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_punit, one_nsmul]
  | @read W A C _ _ M e P ih =>
    change (∑ w : W × P.Measured, (e w.1 * P.readEffect w.2) *
      (∑ a, P.deferred (w.2,x) a * M (w.1,a) c)) =
        ∑ a, P.chronological x a * (∑ w, e w * M (w,a) c)
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ w : W, ∑ a : A, (e w * M (w,a) c) * (∑ z : P.Measured, P.readEffect z * P.deferred (z,x) a) := by
        apply Finset.sum_congr rfl
        intro w _
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ = _ := by
        simp only [ih, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro w _
        ring

/-- Contract a packet against its fixed raw Kraus row and retain the whole
surviving register. -/
noncomputable def readSlice {W A : Type u} [DecidableEq A] (e : W → ℂ) : Matrix A (W × A) ℂ :=
  Matrix.of fun a wa => if a = wa.2 then e wa.1 else 0

theorem chronological_read {W A : Type u} [Fintype W] [Fintype A] [DecidableEq A]
    (M : Matrix (W × A) C ℂ) (e : W → ℂ) (rest : DeferredReadPlan Final A) :
    (DeferredReadPlan.read M e rest).chronological = rest.chronological * (readSlice (A := A) e * M) := by
  ext x c
  change (∑ a, rest.chronological x a * (∑ w, e w * M (w,a) c)) = _
  simp only [Matrix.mul_apply, readSlice, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, zero_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The complete branch Kraus operator agrees with deferred product reads.
Conjugating any density by it therefore preserves every cross term. -/
theorem readSlice_mul_deferred [Fintype Final] [DecidableEq Final] (P : DeferredReadPlan Final C) :
    readSlice (A := Final) P.readEffect * P.deferred = P.chronological := by
  ext x c
  simp only [Matrix.mul_apply, readSlice, Matrix.of_apply, Fintype.sum_prod_type, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact apply_readEffect_deferred P x c

end DeferredReadPlan
open Distillation

private abbrev PhysicalWord (m : ℕ) := Fin m → ZMod 2
private abbrev PhysicalPad (m : ℕ) := PhysicalWord m × PhysicalWord m

/-- Execute the literal encrypted cut and keep the measured word and prover
report as separate recorded coordinates. All other quantum registers stay live. -/
noncomputable def deferredPhysicalRead {m : ℕ} {A B C R : Type u} [Fintype A]
    (pre : Matrix (PhysicalWord m × A) C ℂ)
    (M : Matrix (PhysicalWord m × (R × B)) (PhysicalWord m × A) ℂ)
    (p : PhysicalPad m) : Matrix ((PhysicalWord m × R) × B) C ℂ :=
  Matrix.of fun w c => ∑ x : PhysicalWord m × A,
    M (w.1.1,(w.1.2,w.2)) (x.1 + p.1,x.2) * PauliBinary.sign (p.2 ⬝ᵥ x.1) * pre x c

/-- The basis effect of one original raw/decoded pair. The measured word is
fixed by the actual secret pad and its selected unpadded label. -/
noncomputable def physicalReadEffect {m : ℕ} {R : Type u}
    (p : PhysicalPad m) (y : PhysicalWord m) (raw : R) : PhysicalWord m × R → ℂ :=
  fun z => if z = (y + p.1,raw) then 1 else 0

/-- The physical cut in the deferred schedule has exactly the repository's
native raw branch row, for arbitrary ciphertext matrices and workspace. -/
theorem readSlice_deferredPhysicalRead {m : ℕ} {A B C R : Type u}
    [Fintype A] [Fintype B] [DecidableEq B] [Fintype R]
    (pre : Matrix (PhysicalWord m × A) C ℂ)
    (M : Matrix (PhysicalWord m × (R × B)) (PhysicalWord m × A) ℂ)
    (p : PhysicalPad m) (y : PhysicalWord m) (raw : R) :
    DeferredReadPlan.readSlice (A := B) (physicalReadEffect p y raw) * deferredPhysicalRead pre M p =
      (retainedPaddedBranch M y p * pre).submatrix (fun b => (raw,b)) id := by
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [DeferredReadPlan.readSlice, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, physicalReadEffect, one_mul]
  change (∑ z : PhysicalWord m × R,
    if z = (y + p.1,raw) then
      ∑ x : PhysicalWord m × A,
        M (z.1,(z.2,b)) (x.1 + p.1,x.2) * PauliBinary.sign (p.2 ⬝ᵥ x.1) * pre x c
    else 0) = _
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

/-- A fixed accepted physical read followed by an arbitrary adaptive
continuation has the same chronological branch as its deferred read plan. -/
theorem chronological_deferredPhysicalRead {m : ℕ} {A B C R Final : Type u}
    [Fintype A] [Fintype B] [DecidableEq B] [Fintype R]
    (pre : Matrix (PhysicalWord m × A) C ℂ)
    (M : Matrix (PhysicalWord m × (R × B)) (PhysicalWord m × A) ℂ)
    (p : PhysicalPad m) (y : PhysicalWord m) (raw : R) (rest : DeferredReadPlan Final B) :
    (DeferredReadPlan.read (deferredPhysicalRead pre M p) (physicalReadEffect p y raw) rest).chronological =
      rest.chronological * (retainedPaddedBranch M y p * pre).submatrix (fun b => (raw,b)) id := by
  rw [DeferredReadPlan.chronological_read, readSlice_deferredPhysicalRead]

end QSampVerif.CCZInjection
