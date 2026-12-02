import Theorems.Lem_QSampVerif_IdealSource

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker ComplexConjugate

/-- Record the label of each possibly subnormalized state in a classical register. -/
def recordSourceLabels {L H : Type*} [Fintype L] [DecidableEq L]
    (R : L → Matrix H H ℂ) : Matrix (L × H) (L × H) ℂ :=
  ∑ v : L, Matrix.single v v (1 : ℂ) ⊗ₖ R v

private theorem traceExtracted_recordSourceLabels {L H : Type*} [Fintype L] [DecidableEq L]
    (R : L → Matrix H H ℂ) : traceExtracted (recordSourceLabels R) = ∑ v, R v := by
  ext i j
  simp only [traceExtracted, recordSourceLabels, Matrix.of_apply, Matrix.sum_apply,
    Matrix.kronecker_apply, Matrix.single_apply]
  simp only [and_self, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq']

private theorem recordSourceLabels_sub {L H : Type*} [Fintype L] [DecidableEq L]
    (R G : L → Matrix H H ℂ) :
    recordSourceLabels (fun v => R v - G v) = recordSourceLabels R - recordSourceLabels G := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [recordSourceLabels, Matrix.sum_apply, Matrix.kronecker_apply, Matrix.sub_apply,
    mul_sub, Finset.sum_sub_distrib]

/-- Apply a projective measurement to the unlabelled output and retain the outcome. -/
def measureSourceLabels {L H : Type*} [Fintype L] [DecidableEq L] [Fintype H]
    (P : L → Matrix H H ℂ) (X : Matrix H H ℂ) : Matrix (L × H) (L × H) ℂ :=
  recordSourceLabels fun v => P v * X * P v

private theorem measureSourceLabels_sub {L H : Type*} [Fintype L] [DecidableEq L] [Fintype H]
    (P : L → Matrix H H ℂ) (X Y : Matrix H H ℂ) :
    measureSourceLabels P (X - Y) = measureSourceLabels P X - measureSourceLabels P Y := by
  simp only [measureSourceLabels, Matrix.mul_sub, Matrix.sub_mul, recordSourceLabels_sub]

private theorem traceExtracted_sub {L H : Type*} [Fintype L]
    (X Y : Matrix (L × H) (L × H) ℂ) :
    traceExtracted (X - Y) = traceExtracted X - traceExtracted Y := by
  ext i j
  simp [traceExtracted, Finset.sum_sub_distrib]

/-- Remeasuring the output of a projected branch recovers its recorded label exactly. -/
theorem measureSourceLabels_projected {L H : Type*} [Fintype L] [DecidableEq L] [Fintype H]
    (P : L → Matrix H H ℂ) (R : L → Matrix H H ℂ)
    (hOrth : ∀ v w, P v * P w = if v = w then P w else 0) :
    let G := recordSourceLabels fun v => P v * R v * P v
    measureSourceLabels P (traceExtracted G) = G := by
  dsimp only
  rw [traceExtracted_recordSourceLabels, measureSourceLabels]
  congr 1
  funext v
  rw [Matrix.mul_sum, Matrix.sum_mul, Finset.sum_eq_single v]
  · simp only [← Matrix.mul_assoc, hOrth, if_true]
    rw [Matrix.mul_assoc (P v * R v), hOrth, if_pos rfl]
  · intro w _ hw
    simp [← Matrix.mul_assoc, hOrth, Ne.symm hw]
  · simp

/-- The reconstruction error in Section 12 depends only on the difference between the real
labelled state and its projected part. The identity holds on arbitrary matrix inputs. -/
theorem source_label_reconstruction {L H : Type*} [Fintype L] [DecidableEq L] [Fintype H]
    (P : L → Matrix H H ℂ) (R : L → Matrix H H ℂ)
    (hOrth : ∀ v w, P v * P w = if v = w then P w else 0) :
    let real := recordSourceLabels R
    let good := recordSourceLabels fun v => P v * R v * P v
    real - measureSourceLabels P (traceExtracted real) =
      (real - good) - measureSourceLabels P (traceExtracted (real - good)) := by
  dsimp only
  rw [traceExtracted_sub, measureSourceLabels_sub, measureSourceLabels_projected P R hOrth]
  abel

/-- Split a Kraus operator into projector success and failure. The difference from its
successful part is the sum of three terms with a failure on at least one side. -/
theorem source_projector_defect {H E : Type*} [Fintype H] [Fintype E] [DecidableEq H]
    (P : Matrix H H ℂ) (A : Matrix H E ℂ) (X : Matrix E E ℂ) :
    let G := P * A
    let B := (1 - P) * A
    A * X * Aᴴ - G * X * Gᴴ = G * X * Bᴴ + B * X * Gᴴ + B * X * Bᴴ := by
  let G := P * A
  let B := (1 - P) * A
  change A * X * Aᴴ - G * X * Gᴴ = G * X * Bᴴ + B * X * Gᴴ + B * X * Bᴴ
  have hSplit : A = G + B := by simp [G, B, Matrix.sub_mul]
  conv_lhs => rw [hSplit]
  simp only [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
  abel

/-- Splitting each operator of a normalized Kraus family into its successful and failed parts
gives a normalized family with the branch bit added to the record. -/
theorem source_projector_split_kraus {J H E : Type*} [Fintype J] [Fintype H]
    [Fintype E] [DecidableEq H] [DecidableEq E]
    (P : J → Matrix H H ℂ) (A : J → Matrix H E ℂ)
    (hSelf : ∀ j, (P j)ᴴ = P j) (hProj : ∀ j, P j * P j = P j)
    (hA : IsKrausFamily A) :
    IsKrausFamily (fun p : J × Bool => (if p.2 then 1 - P p.1 else P p.1) * A p.1) := by
  unfold IsKrausFamily at *
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans hA
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, if_true, if_false, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hSelf, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (P j) (P j), hProj, ← Matrix.mul_assoc (1 - P j) (1 - P j)]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, hProj, sub_self,
    sub_zero, sub_add_cancel]

end QSampVerif
