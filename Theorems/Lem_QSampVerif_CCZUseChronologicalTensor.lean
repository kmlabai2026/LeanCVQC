import Theorems.Lem_QSampVerif_CCZUseTensorFactor

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open scoped Matrix Classical Kronecker

private def tensorUse {I A B : Type*} [Fintype I] (K : I → Matrix B A ℂ) :
    Matrix (I → B) (I → A) ℂ :=
  tensorCopyKraus (fun i (_ : Unit) => K i) (fun _ => ())

private theorem tensorUse_mul {I A B C : Type*} [Fintype I] [DecidableEq I] [Fintype B]
    (F : I → Matrix C B ℂ) (G : I → Matrix B A ℂ) :
    tensorUse F * tensorUse G = tensorUse (fun i => F i * G i) := by
  ext u v
  simp only [Matrix.mul_apply, tensorUse, tensorCopyKraus, Matrix.of_apply,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i b => F i (u i) b * G i b (v i))).symm

private theorem tensorUse_identity {I A : Type*} [Fintype I] [DecidableEq A] :
    tensorUse (fun _ : I => (1 : Matrix A A ℂ)) = 1 := by
  ext u v
  by_cases h : u = v
  · subst v
    simp [tensorUse, tensorCopyKraus]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    simp only [tensorUse, tensorCopyKraus, Matrix.of_apply, Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

/-- A primitive supported at one coordinate, with identity on all other coordinates. -/
def localUseOperator {I A : Type*} [Fintype I] [DecidableEq I] [DecidableEq A]
    (i : I) (F : Matrix A A ℂ) : Matrix (I → A) (I → A) ℂ :=
  tensorUse (fun j => if j = i then F else 1)

private theorem tensorUse_chronological {I A : Type*}
    [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (steps : List (I × Matrix A A ℂ)) (initial : I → Matrix A A ℂ) :
    steps.foldl (fun acc g => localUseOperator g.1 g.2 * acc) (tensorUse initial) =
      tensorUse (fun i => steps.foldl (fun acc g => if i = g.1 then g.2 * acc else acc) (initial i)) := by
  induction steps generalizing initial with
  | nil => rfl
  | cons g tail ih =>
    simp only [List.foldl_cons]
    have hbase : localUseOperator g.1 g.2 * tensorUse initial =
        tensorUse (fun i => (if i = g.1 then g.2 else 1) * initial i) :=
      tensorUse_mul _ _
    rw [hbase, ih]
    congr 1
    funext i
    by_cases h : i = g.1 <;> simp [h]

/-- After fixing the actual reported branch, a chronological interleaving of
disjoint-support operations factors by injection coordinate. Each coordinate
preserves its own gate order, and the equality acts on entangled inputs. -/
theorem replayLocalUseOperations_eq_tensor {I A : Type*}
    [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (steps : List (I × Matrix A A ℂ)) :
    steps.foldl (fun acc g => localUseOperator g.1 g.2 * acc) 1 =
      tensorCopyKraus
        (fun i (_ : Unit) => steps.foldl (fun acc g => if i = g.1 then g.2 * acc else acc) 1)
        (fun _ => ()) := by
  have hId : tensorUse (fun _ : I => (1 : Matrix A A ℂ)) = 1 := tensorUse_identity
  change _ = tensorUse (fun i => steps.foldl (fun acc g => if i = g.1 then g.2 * acc else acc) 1)
  rw [← hId]
  exact tensorUse_chronological steps (fun _ => 1)

/-- Along a fixed report path, a correction on the surviving magic wires commutes
with any later readout on the disjoint data wires. The correction may change the
surviving dimension by consuming fresh resources, and the matrices may include an
arbitrary reference among the spectator wires. -/
theorem moveCorrectionPastDisjointRead {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (read : Matrix B A ℂ) (correct : Matrix D C ℂ) :
    (read ⊗ₖ (1 : Matrix D D ℂ)) * ((1 : Matrix A A ℂ) ⊗ₖ correct) =
      ((1 : Matrix B B ℂ) ⊗ₖ correct) * (read ⊗ₖ (1 : Matrix C C ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]

end QSampVerif.CCZInjection
