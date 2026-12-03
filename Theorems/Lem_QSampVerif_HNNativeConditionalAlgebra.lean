import Theorems.Lem_QSampVerif_HNExactObservablePairs

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms
open scoped Matrix Classical

noncomputable section

def flagSector (s : Bool) : SourceOperator :=
  Matrix.diagonal fun x => if x conditionalFlag = s then 1 else 0

theorem sourceAuxZ_eq_diagonal (i : Fin 11) :
    sourceAuxZ i = Matrix.diagonal (fun x : Qubits 11 => answerSign (x i)) := by
  apply matrix_eq_via_mulVec
  intro ψ
  funext x
  rw [sourceAuxZ_mulVec, Matrix.mulVec_diagonal]

theorem observableProjector_flagZ (s : Bool) :
    observableProjector (.small .auxiliaryZ) s = flagSector s := by
  rw [observableProjector, observableMatrix_flagZ, sourceAuxZ_eq_diagonal]
  ext x y
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul, flagSector]
  by_cases h : x = y
  · subst y
    cases s <;> cases x conditionalFlag <;> norm_num [answerSign]
  · simp [h]

theorem flagSector_sum : flagSector false + flagSector true = 1 := by
  ext x y
  by_cases h : x = y
  · subst y
    cases hbit : x conditionalFlag <;> simp [flagSector, hbit]
  · simp [flagSector, h]

theorem flagSector_product (s t : Bool) :
    flagSector s * flagSector t = if s = t then flagSector s else 0 := by
  unfold flagSector
  rw [Matrix.diagonal_mul_diagonal]
  ext x y
  by_cases h : x = y
  · subst y
    cases s <;> cases t <;> cases x conditionalFlag <;> norm_num [Matrix.diagonal_apply]
  · by_cases hst : s = t <;> simp [h, hst]

theorem flagSector_commutes_parity (s : Bool) (p : ParityLabel 9) :
    Commute (parityWithAux p.1 p.2) (flagSector s) := by
  show parityWithAux p.1 p.2 * flagSector s = flagSector s * parityWithAux p.1 p.2
  unfold flagSector
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : x conditionalFlag = y conditionalFlag
  · rw [h, mul_comm]
  · simp only [parityWithAux_aux_ne p.1 p.2 x y conditionalFlag (by decide) h, zero_mul, mul_zero]

theorem flagX_interchanges_sector (s : Bool) :
    sourceAuxX conditionalFlag * flagSector s = flagSector (!s) * sourceAuxX conditionalFlag := by
  apply matrix_eq_via_mulVec
  intro ψ
  funext x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sourceAuxX_mulVec, flagSector, flagSector,
    Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, sourceAuxX_mulVec]
  rw [Function.update_self]
  cases s <;> cases x conditionalFlag <;> simp

theorem conditionalParity_eq_blocks (a b : ParityLabel 9) :
    conditionalParity a b = flagSector false * parityWithAux a.1 a.2 + flagSector true * parityWithAux b.1 b.2 := by
  ext x y
  unfold conditionalParity flagSector
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.diagonal_mul]
  cases x conditionalFlag <;> simp

private theorem sectorParity_product (p q : ParityLabel 9) (s t : Bool) :
    (flagSector s * parityWithAux p.1 p.2) * (flagSector t * parityWithAux q.1 q.2) =
      if s = t then flagSector s * (parityWithAux p.1 p.2 * parityWithAux q.1 q.2) else 0 := by
  calc
    _ = flagSector s * (parityWithAux p.1 p.2 * flagSector t) * parityWithAux q.1 q.2 := by noncomm_ring
    _ = flagSector s * (flagSector t * parityWithAux p.1 p.2) * parityWithAux q.1 q.2 := by
      rw [(flagSector_commutes_parity t p).eq]
    _ = (flagSector s * flagSector t) * (parityWithAux p.1 p.2 * parityWithAux q.1 q.2) := by noncomm_ring
    _ = _ := by rw [flagSector_product]; split <;> simp_all

theorem conditionalParity_square (a b : ParityLabel 9) : conditionalParity a b * conditionalParity a b = 1 := by
  rw [conditionalParity_eq_blocks, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
  simp only [sectorParity_product, if_true, Bool.false_eq_true, Bool.true_eq_false, if_false,
    parityWithAux_square, Matrix.mul_one, zero_add, add_zero, flagSector_sum]

theorem productX_square (p : ParityLabel 9) :
    observableMatrix (.small (.productX p)) * observableMatrix (.small (.productX p)) = 1 := by
  let P := parityWithAux p.1 p.2
  let X := sourceAuxX conditionalFlag
  rw [observableMatrix_productX]
  change (P * X) * (P * X) = 1
  calc
    _ = P * (X * P) * X := by noncomm_ring
    _ = P * (P * X) * X := by rw [(parityWithAux_commutes_X p conditionalFlag (by decide)).symm.eq]
    _ = (P * P) * (X * X) := by noncomm_ring
    _ = _ := by rw [show P * P = 1 from parityWithAux_square p.1 p.2,
      show X * X = 1 from sourceAuxX_square conditionalFlag, Matrix.one_mul]

theorem observableSmall_square (p : Small 9) :
    observableMatrix (.small p) * observableMatrix (.small p) = 1 := by
  cases p with
  | parity a => rw [observableMatrix_parity, parityWithAux_square]
  | auxiliaryX => rw [observableMatrix_flagX, sourceAuxX_square]
  | auxiliaryZ => rw [observableMatrix_flagZ, sourceAuxZ_square]
  | productX a => exact productX_square a
  | conjugate a b => rw [observableMatrix_conditional, conditionalParity_square]

theorem conditionalParity_chooses (a b : ParityLabel 9) (s : Bool) :
    conditionalParity a b * flagSector s =
      parityWithAux (if s then b else a).1 (if s then b else a).2 * flagSector s := by
  rw [conditionalParity_eq_blocks, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    (flagSector_commutes_parity s a).eq, (flagSector_commutes_parity s b).eq,
    ← Matrix.mul_assoc (flagSector false), ← Matrix.mul_assoc (flagSector true), flagSector_product, flagSector_product]
  cases s
  · simp only [ite_true, Bool.false_eq_true, Bool.true_eq_false, if_false, Matrix.zero_mul, add_zero]
    exact (flagSector_commutes_parity false a).symm.eq
  · simp only [ite_true, Bool.false_eq_true, if_false, Matrix.zero_mul, zero_add]
    exact (flagSector_commutes_parity true b).symm.eq

private theorem flipProduct_sector (p d : ParityLabel 9) (s : Bool) :
    (parityWithAux p.1 p.2 * sourceAuxX conditionalFlag) * (flagSector s * parityWithAux d.1 d.2) =
      flagSector (!s) * (parityWithAux p.1 p.2 * parityWithAux d.1 d.2) * sourceAuxX conditionalFlag := by
  let P := parityWithAux p.1 p.2
  let D := parityWithAux d.1 d.2
  let X := sourceAuxX conditionalFlag
  change (P * X) * (flagSector s * D) = _
  calc
    _ = P * (X * flagSector s) * D := by noncomm_ring
    _ = P * (flagSector (!s) * X) * D := by rw [show X * flagSector s = _ from flagX_interchanges_sector s]
    _ = (P * flagSector (!s)) * (X * D) := by noncomm_ring
    _ = (flagSector (!s) * P) * (D * X) := by
      rw [show P * flagSector (!s) = _ from (flagSector_commutes_parity (!s) p).eq,
        show X * D = _ from (parityWithAux_commutes_X d conditionalFlag (by decide)).symm.eq]
    _ = _ := by noncomm_ring

/-- The measured product reflection implements the exact swap of the
conditional blocks whenever its source factor conjugates the two parities. -/
theorem productX_commutes_conditional (a b r : ParityLabel 9)
    (hab : parityWithAux r.1 r.2 * parityWithAux a.1 a.2 * parityWithAux r.1 r.2 = parityWithAux b.1 b.2) :
    Commute (observableMatrix (.small (.productX r))) (observableMatrix (.small (.conjugate a b))) := by
  have hSq := parityWithAux_square r.1 r.2
  have hAB : parityWithAux r.1 r.2 * parityWithAux a.1 a.2 = parityWithAux b.1 b.2 * parityWithAux r.1 r.2 := by
    rw [← hab]
    rw [Matrix.mul_assoc (parityWithAux r.1 r.2 * parityWithAux a.1 a.2), hSq, Matrix.mul_one]
  have hBA : parityWithAux r.1 r.2 * parityWithAux b.1 b.2 = parityWithAux a.1 a.2 * parityWithAux r.1 r.2 := by
    rw [← hab, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hSq, Matrix.one_mul]
  show observableMatrix (.small (.productX r)) * observableMatrix (.small (.conjugate a b)) =
    observableMatrix (.small (.conjugate a b)) * observableMatrix (.small (.productX r))
  rw [observableMatrix_productX, observableMatrix_conditional, conditionalParity_eq_blocks, Matrix.mul_add,
    flipProduct_sector r a false, flipProduct_sector r b true, hAB, hBA, Matrix.add_mul]
  simp only [Bool.not_false, Bool.not_true]
  noncomm_ring

end

end QSampVerif.HNTest.NativeMeasurement
