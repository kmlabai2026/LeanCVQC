import Theorems.Lem_QSampVerif_TrapCodeLowWeightParallelBell

set_option autoImplicit false

namespace QSampVerif.TrapCode

open PauliBinary
open scoped Matrix Classical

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

end QSampVerif.TrapCode
