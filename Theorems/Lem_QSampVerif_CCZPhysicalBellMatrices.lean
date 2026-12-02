import Theorems.Lem_QSampVerif_UnusedTerminalOutputs
import Theorems.Lem_QSampVerif_TrapCodeLowWeightParallelBell

set_option autoImplicit false

namespace QSampVerif.TrapCode

open PauliBinary
open scoped Matrix Kronecker Classical

private def xFaultInput {v : ℕ} (e f : Pad (Positions v)) (a z : Report v) : BellRecord v :=
  (a + e.x, (z + f.x) + (a + e.x))

private theorem packet_xor_self {ι : Type*} (a : BinaryWord ι) : a + a = 0 := by
  funext i
  exact (by decide : ∀ b : ZMod 2, b + b = 0) (a i)

private def bellInputCoordinates (v n : ℕ) (e f : Fin n → Pad (Positions v)) :
    ((Fin n → Report v) × (Fin n → Report v)) ≃ (Fin n → BellRecord v) where
  toFun p i := xFaultInput (e i) (f i) (p.1 i) (p.2 i)
  invFun p := (fun i => (p i).1 + (e i).x, fun i => ((p i).2 + (p i).1) + (f i).x)
  left_inv p := by
    apply Prod.ext <;> funext i
    · change p.1 i + (e i).x + (e i).x = p.1 i
      rw [add_assoc, packet_xor_self, add_zero]
    · change ((p.2 i + (f i).x) + (p.1 i + (e i).x)) + (p.1 i + (e i).x) + (f i).x = p.2 i
      calc
        _ = p.2 i + ((f i).x + (f i).x) + ((p.1 i + (e i).x) + (p.1 i + (e i).x)) := by abel
        _ = _ := by rw [packet_xor_self, packet_xor_self, add_zero, add_zero]
  right_inv p := by
    funext i
    apply Prod.ext
    · change (p i).1 + (e i).x + (e i).x = (p i).1
      rw [add_assoc, packet_xor_self, add_zero]
    · change (((p i).2 + (p i).1) + (f i).x + (f i).x) +
        (((p i).1 + (e i).x) + (e i).x) = (p i).2
      rw [add_assoc ((p i).2 + (p i).1), packet_xor_self, add_zero,
        add_assoc (p i).1, packet_xor_self, add_zero, add_assoc, packet_xor_self, add_zero]

private noncomputable def rawFaultWeight {v : ℕ} (e f : Pad (Positions v))
    (raw : BellRecord v) (a : Report v) : ℂ :=
  plusTrapScale (Positions v) * sign (raw.1 ⬝ᵥ a) *
    sign ((e.z ⬝ᵥ (a + e.x)) + (f.z ⬝ᵥ (raw.2 + f.x)))

/-- Physical row matrix of any number of disjoint Bell reads. It applies the
transversal CNOTs, then the fixed Paulis, then the X/Z basis rotations. Rows
are indexed by the original physical reports. -/
noncomputable def bellReadMatrix (v n : ℕ) (e f : Fin n → Pad (Positions v)) :
    Matrix (Fin n → BellRecord v) (Fin n → BellRecord v) ℂ :=
  Matrix.of fun raw input =>
    let ab := (bellInputCoordinates v n e f).symm input
    if ab.2 = (fun i => (raw i).2) then ∏ i, rawFaultWeight (e i) (f i) (raw i) (ab.1 i) else 0

theorem bellReadMatrix_apply {Ref : Type*} (v n : ℕ) (e f : Fin n → Pad (Positions v))
    (ψ : (Fin n → BellRecord v) → Ref → ℂ) (raw : Fin n → BellRecord v) (r : Ref) :
    (bellReadMatrix v n e f *ᵥ (ψ · r)) raw =
      ∑ a : Fin n → Report v, (∏ i, rawFaultWeight (e i) (f i) (raw i) (a i)) *
        ψ (fun i => xFaultInput (e i) (f i) (a i) (raw i).2) r := by
  let E := bellInputCoordinates v n e f
  simp only [Matrix.mulVec, dotProduct, bellReadMatrix, Matrix.of_apply]
  rw [← Equiv.sum_comp E]
  simp only [E, Equiv.symm_apply_apply, Fintype.sum_prod_type, ite_mul, zero_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

/-- The independently encrypted Bell input packets, as a matrix from the
logical data and first-endpoint bits to their joint physical basis. -/
noncomputable def bellPacketMatrix (v n : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Fin n → Pad (Positions v)) :
    Matrix (Fin n → BellRecord v) (Fin n → BellLabel) ℂ :=
  Matrix.of fun words labels =>
    ∏ i, encodedPairKernel v π (p i) (q i) (words i).1 (words i).2 (labels i)

theorem bellPacketMatrix_apply {Ref : Type*} (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (p q : Fin n → Pad (Positions v))
    (ψ : (Fin n → BellLabel) → Ref → ℂ) (words : Fin n → BellRecord v) (r : Ref) :
    (bellPacketMatrix v n π p q *ᵥ (ψ · r)) words = encodeBellPairs v n π p q ψ words r := rfl

/-- The actual Kraus row after encoding, keeping every physical report and
acting on the original jointly entangled input for the selected invocation. -/
theorem bellReadMatrix_mul_bellPacketMatrix {Ref : Type*} (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (p q e f : Fin n → Pad (Positions v))
    (ψ : (Fin n → BellLabel) → Ref → ℂ) (raw : Fin n → BellRecord v) (r : Ref) :
    ((bellReadMatrix v n e f * bellPacketMatrix v n π p q) *ᵥ (ψ · r)) raw =
      attackedBellPairs v n π p q e f ψ raw r := by
  rw [← Matrix.mulVec_mulVec]
  exact bellReadMatrix_apply v n e f (encodeBellPairs v n π p q ψ) raw r

/-- The same physical matrix without faults gives the literal raw Bell readout
on arbitrary physical packets and untouched reference, including malformed inputs. -/
theorem bellReadMatrix_clean {Ref : Type*} (v n : ℕ)
    (φ : (Fin n → BellRecord v) → Ref → ℂ) (raw : Fin n → BellRecord v) (r : Ref) :
    (bellReadMatrix v n (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) *ᵥ (φ · r)) raw =
      measureRawPairs v n φ raw r := by
  rw [bellReadMatrix_apply]
  simp only [rawFaultWeight, xFaultInput, add_zero, zero_dotProduct, sign_zero, mul_one]
  rfl

private noncomputable def bellColumnPhase {v n : ℕ} (e f : Fin n → Pad (Positions v))
    (p : (Fin n → Report v) × (Fin n → Report v)) : ℂ :=
  ∏ i, PauliBinary.sign ((e i).z ⬝ᵥ (p.1 i + (e i).x) + (f i).z ⬝ᵥ (p.2 i + (f i).x))

private theorem bellColumnPhase_unit {v n : ℕ} (e f : Fin n → Pad (Positions v))
    (p : (Fin n → Report v) × (Fin n → Report v)) :
    star (bellColumnPhase e f p) * bellColumnPhase e f p = 1 := by
  unfold bellColumnPhase
  rw [star_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  have hs : ∀ z : ZMod 2, star (PauliBinary.sign z) * PauliBinary.sign z = 1 := by
    intro z
    have h : z = 0 ∨ z = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) z
    rcases h with rfl | rfl <;> simp
  exact hs _

/-- The actual parallel transversal Bell operator, including any fixed
physical Pauli before readout, is an isometry on all input packets. -/
theorem bellReadMatrix_isometry (v n : ℕ) (e f : Fin n → Pad (Positions v)) :
    (bellReadMatrix v n e f)ᴴ * bellReadMatrix v n e f = 1 := by
  let W := Fin n → Report v
  let C := Fin n → BellRecord v
  let E : W × W ≃ C := bellInputCoordinates v n e f
  let F : C ≃ W × W := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Report v) (fun _ => Report v)
  let T (_ : Fin n) (_ : Unit) : Matrix (Report v) (Report v) ℂ :=
    fun a b => plusTrapScale (Positions v) * PauliBinary.sign (a ⬝ᵥ b)
  let A : Matrix W W ℂ := tensorCopyKraus T (fun _ => ())
  have hA : Aᴴ * A = 1 := by
    have hT (i : Fin n) : QAlgorithms.IsKrausFamily (T i) := by
      unfold QAlgorithms.IsKrausFamily
      simp only [Fintype.sum_unique]
      exact physicalFourierMatrix_isometry
    have h := tensorCopyKraus_normalized T hT
    unfold QAlgorithms.IsKrausFamily at h
    have hOne (s : Fin n → Unit) : s = fun _ => () := funext fun _ => Subsingleton.elim _ _
    simpa only [hOne, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_unit,
      one_pow, one_nsmul] using h
  let P : Matrix (W × W) C ℂ := Matrix.of fun z x =>
    if z = E.symm x then bellColumnPhase e f z else 0
  have hP : Pᴴ * P = 1 := by
    ext x y
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, P, Matrix.of_apply, apply_ite (star : ℂ → ℂ), star_zero,
      ite_mul, zero_mul]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    by_cases h : x = y
    · subst y
      rw [if_pos rfl, bellColumnPhase_unit, Matrix.one_apply_eq]
    · have hs : E.symm x ≠ E.symm y := fun h' => h (E.symm.injective h')
      rw [if_neg hs, mul_zero, Matrix.one_apply_ne h]
  let B : Matrix (W × W) (W × W) ℂ := A ⊗ₖ (1 : Matrix W W ℂ)
  have hB : Bᴴ * B = 1 := by
    unfold B
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.one_kronecker_one]
  have hRead : bellReadMatrix v n e f = (B * P).submatrix F id := by
    ext raw x
    rw [Matrix.submatrix_apply, Matrix.mul_apply]
    simp only [P, Matrix.of_apply, mul_ite, mul_zero, id_eq]
    let z := E.symm x
    change (if z.2 = fun i => (raw i).2 then ∏ i, rawFaultWeight (e i) (f i) (raw i) (z.1 i) else 0) =
      ∑ q : W × W, if q = z then B (F raw) q * bellColumnPhase e f q else 0
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    change (if z.2 = fun i => (raw i).2 then ∏ i, rawFaultWeight (e i) (f i) (raw i) (z.1 i) else 0) =
      (A (F raw).1 z.1 * (1 : Matrix W W ℂ) (F raw).2 z.2) * bellColumnPhase e f z
    rw [Matrix.one_apply]
    have hz : (F raw).2 = (fun i => (raw i).2) := rfl
    rw [hz]
    by_cases h : z.2 = fun i => (raw i).2
    · rw [if_pos h, if_pos h.symm, mul_one]
      unfold A bellColumnPhase
      simp only [tensorCopyKraus, Matrix.of_apply, T, rawFaultWeight, ← Finset.prod_mul_distrib]
      rw [h]
      rfl
    · rw [if_neg h, if_neg (fun e => h e.symm), mul_zero, zero_mul]
  rw [hRead, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id,
    Matrix.conjTranspose_mul, Matrix.mul_assoc Pᴴ, ← Matrix.mul_assoc Bᴴ, hB, Matrix.one_mul, hP]

/-- Both operator products required by ciphertext-reference transport. -/
theorem bellReadMatrix_unitary (v n : ℕ) (e f : Fin n → Pad (Positions v)) :
    (bellReadMatrix v n e f)ᴴ * bellReadMatrix v n e f = 1 ∧
      bellReadMatrix v n e f * (bellReadMatrix v n e f)ᴴ = 1 :=
  ⟨bellReadMatrix_isometry v n e f, mul_eq_one_comm.mp (bellReadMatrix_isometry v n e f)⟩

end QSampVerif.TrapCode
