import Theorems.Lem_QSampVerif_CCZNativeLoadedRounds
import Theorems.Lem_QSampVerif_DistillationOuterSchedule

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Kronecker MatrixOrder ComplexOrder Classical

private theorem mul_two_sided_unitary {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (U : Matrix C B ℂ) (P : Matrix B A ℂ)
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (hP : Pᴴ * P = 1 ∧ P * Pᴴ = 1) :
    (U * P)ᴴ * (U * P) = 1 ∧ (U * P) * (U * P)ᴴ = 1 := by
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U,
      hU.1, Matrix.one_mul, hP.1]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P Pᴴ,
      hP.2, Matrix.one_mul, hU.2]

private theorem unitary_reindex_rows {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] (e : C ≃ B) (U : Matrix B A ℂ)
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) :
    let M := U.submatrix e id
    Mᴴ * M = 1 ∧ M * Mᴴ = 1 := by
  dsimp only
  constructor
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id, hU.1]
  · rw [Matrix.conjTranspose_submatrix]
    calc
      _ = (U * Uᴴ).submatrix e e := by
        simpa only [Equiv.coe_refl] using Matrix.submatrix_mul_equiv U Uᴴ e (Equiv.refl _) e
      _ = _ := by rw [hU.2, Matrix.submatrix_one_equiv]

private theorem unitary_tensorIdentity {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] (U : Matrix B A ℂ)
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) :
    let M := U ⊗ₖ (1 : Matrix C C ℂ)
    Mᴴ * M = 1 ∧ M * Mᴴ = 1 := by
  dsimp only
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    hU.1, hU.2, Matrix.one_mul, Matrix.one_kronecker_one, and_self]

private def permutePhysicalPacket {v : ℕ} (π : Equiv.Perm (Positions v)) : Equiv.Perm (Report v) :=
  Equiv.arrowCongr π.symm (Equiv.refl _)

private abbrev DirectWord (v : ℕ) := Fin (3 * 7 ^ v) → ZMod 2
private abbrev BellWord (v n : ℕ) := Fin (n * (3 * 7 ^ v + 3 * 7 ^ v)) → ZMod 2

/-- Physical direct cuts remain 2-sided unitary before the read when their
packets are present in the original basis. -/
theorem preparePhysicalDirectRead_unitary {A C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    (v : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (P : Matrix (Report v × A) C ℂ) (hP : Pᴴ * P = 1 ∧ P * Pᴴ = 1) :
    let W := preparePhysicalDirectRead v basis π P
    Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
  let U := physicalPacketBasisMatrix v basis ⊗ₖ (1 : Matrix A A ℂ)
  let e : DirectWord v × A ≃ Report v × A :=
    ((useReportWord v).symm.trans (permutePhysicalPacket π)).prodCongr (Equiv.refl _)
  exact unitary_reindex_rows e (U * P)
    (mul_two_sided_unitary U P (unitary_tensorIdentity _ (physicalPacketBasisMatrix_unitary v basis)) hP)

/-- A full physical Bell cut has the same unitary property, including both
computational-word relabeling and the exact trap permutation. -/
theorem preparePhysicalBellRead_unitary {A C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    (v n : ℕ) (π : Equiv.Perm (Positions v))
    (P : Matrix ((Fin n → BellRecord v) × A) C ℂ) (hP : Pᴴ * P = 1 ∧ P * Pᴴ = 1) :
    let W := preparePhysicalBellRead v n π P
    Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
  let zero : Fin n → Pad (Positions v) := fun _ => ⟨0,0⟩
  let U := bellReadMatrix v n zero zero ⊗ₖ (1 : Matrix A A ℂ)
  let Pπ : Equiv.Perm (BellRecord v) :=
    (permutePhysicalPacket π).prodCongr (permutePhysicalPacket π)
  let e : BellWord v n × A ≃ (Fin n → BellRecord v) × A :=
    ((packBellWords v n).symm.trans (Equiv.piCongrRight fun _ => Pπ)).prodCongr (Equiv.refl _)
  exact unitary_reindex_rows e (U * P)
    (mul_two_sided_unitary U P (unitary_tensorIdentity _ (bellReadMatrix_unitary v n zero zero)) hP)

private def lastPacketBasisEquiv (v n : ℕ) (Ref : Type*) :
    Report v × (RegisterBasis v n × Ref) ≃ RegisterBasis v (n+1) × Ref where
  toFun a := (Fin.snoc a.2.1 a.1,a.2.2)
  invFun a := (a.1 (Fin.last n), Fin.init a.1,a.2)
  left_inv a := by simp only [Fin.snoc_last, Fin.init_snoc, Prod.eta]
  right_inv a := by simp only [Fin.snoc_init_self, Prod.eta]

theorem lastPacketPreparation_unitary {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) :
    let W := lastPacketPreparation v n Ref
    Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
  let e := lastPacketBasisEquiv v n Ref
  have h : lastPacketPreparation v n Ref = (1 : Matrix (RegisterBasis v (n+1) × Ref)
      (RegisterBasis v (n+1) × Ref) ℂ).submatrix e id := by
    ext row col
    simp only [lastPacketPreparation, Matrix.of_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
    have hrow : e row = (Fin.snoc row.2.1 row.1,row.2.2) := rfl
    by_cases hr : col = e row <;> simp [← hrow, hr, eq_comm]
  rw [h]
  exact unitary_reindex_rows e _ (by simp)

/-- For any loaded read isometry, splitting off the computed raw word preserves
the normalized maximally mixed reference and its private auxiliary system.
The matrix need not be square in the original basis labels. -/
theorem loadedRound_reference_transport {m : ℕ} {L₀ L S : Type*}
    [Fintype L₀] [Fintype L] [Fintype S] [DecidableEq L₀] [DecidableEq L] [DecidableEq S]
    (W : Matrix ((Fin m → ZMod 2) × L) L₀ ℂ)
    (hW : Wᴴ * W = 1 ∧ W * Wᴴ = 1) (Ω : Matrix S S ℂ) :
    let e := (Equiv.prodAssoc (Fin m → ZMod 2) L S).symm
    let T := (W ⊗ₖ (1 : Matrix S S ℂ)).submatrix e id
    Tᴴ * T = 1 ∧ T * liveReference L₀ Ω * Tᴴ = extendMeasuredReference m (liveReference L Ω) := by
  let e := (Equiv.prodAssoc (Fin m → ZMod 2) L S).symm
  let U := W ⊗ₖ (1 : Matrix S S ℂ)
  let T := U.submatrix e id
  change Tᴴ * T = 1 ∧ T * liveReference L₀ Ω * Tᴴ = extendMeasuredReference m (liveReference L Ω)
  have hCard : (Fintype.card L₀ : ℂ) = (Fintype.card ((Fin m → ZMod 2) × L) : ℂ) := by
    simpa only [hW.1, hW.2, Matrix.trace_one] using Matrix.trace_mul_comm Wᴴ W
  have hReference : U * liveReference L₀ Ω * Uᴴ = liveReference ((Fin m → ZMod 2) × L) Ω := by
    simp only [U, liveReference, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
      hW.2, hCard]
  refine ⟨(unitary_reindex_rows e U (unitary_tensorIdentity (C := S) W hW)).1,?_⟩
  calc
    _ = (U * liveReference L₀ Ω * Uᴴ).submatrix e e := by
      dsimp only [T]
      rw [Matrix.conjTranspose_submatrix]
      have hFirst : U.submatrix e id * liveReference L₀ Ω =
          (U * liveReference L₀ Ω).submatrix e id := by
        simpa only [Equiv.coe_refl, Matrix.submatrix_id_id] using
          Matrix.submatrix_mul_equiv U (liveReference L₀ Ω) e (Equiv.refl _) id
      rw [hFirst]
      simpa only [Equiv.coe_refl] using
        Matrix.submatrix_mul_equiv (U * liveReference L₀ Ω) Uᴴ e (Equiv.refl _) e
    _ = _ := by
      rw [hReference]
      exact liveReference_split (Equiv.refl ((Fin m → ZMod 2) × L)) Ω

/-- Close one fully loaded cut under an arbitrary complete contractive
prover operation. The outer Fourier index includes the actual raw report. -/
theorem loadedRound_referenceBudget {m : ℕ} {L₀ L S R : Type*}
    [Fintype L₀] [Fintype L] [Fintype S] [Fintype R]
    [DecidableEq L₀] [DecidableEq L] [DecidableEq S]
    (W : Matrix ((Fin m → ZMod 2) × L) L₀ ℂ)
    (hW : Wᴴ * W = 1 ∧ W * Wᴴ = 1)
    (Ω : Matrix S S ℂ) (hΩ : (liveReference L Ω).PosSemidef)
    (G : Matrix (L₀ × S) (L₀ × S) ℂ)
    (M : Matrix ((Fin m → ZMod 2) × (R × (L × S))) ((Fin m → ZMod 2) × (L × S)) ℂ)
    (hM : IsKrausContraction M) :
    let T := (W ⊗ₖ (1 : Matrix S S ℂ)).submatrix (Equiv.prodAssoc (Fin m → ZMod 2) L S).symm id
    (∑ q : (Fin m → ZMod 2) × (Fin m → ZMod 2), ∑ r : R,
      refMass (liveReference L Ω) (retainedPauliResidual (M * (T * G * Tᴴ)) q r)) ≤
      refMass (liveReference L₀ Ω) G := by
  let h := loadedRound_reference_transport W hW Ω
  exact outerResidual_joint_reference_transport _ h.1 G M hM
    (liveReference L Ω) hΩ (liveReference L₀ Ω) h.2

end QSampVerif.CCZInjection
