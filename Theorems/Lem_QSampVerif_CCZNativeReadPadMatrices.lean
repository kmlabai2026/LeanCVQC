import Theorems.Lem_QSampVerif_CCZNativeClearFrames

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.TrapCode

open PauliBinary
open scoped Matrix Kronecker Classical

/-- Attach the joint packet pad to an arbitrary independent spectator
operator, retaining every off-diagonal amplitude. -/
theorem packetBankPadMatrix_tensor_mulVec {I Ref : Type*} [Fintype I] [Fintype Ref]
    {v : ℕ} (π : Equiv.Perm (Positions v)) (p : I → Pad (Positions v))
    (F : Matrix Ref Ref ℂ) (φ : (I → Report v) × Ref → ℂ) (a : I → Report v) (r : Ref) :
    ((packetBankPadMatrix π p ⊗ₖ F) *ᵥ φ) (a,r) =
      applyPacketPads π p (fun x t => (F *ᵥ (fun y => φ (x,y))) t) a r := by
  change (∑ z : (I → Report v) × Ref, (packetBankPadMatrix π p ⊗ₖ F) (a,r) z * φ z) = _
  rw [Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, packetBankPadMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (fun i => rawZIndex π (p i) (a i))]
  · simp only [if_true, mul_assoc, ← Finset.mul_sum]
    rfl
  · intro x _ h
    simp only [h, if_false, zero_mul, Finset.sum_const_zero]
  · simp

end QSampVerif.TrapCode

namespace QSampVerif.CCZInjection

open TrapCode PauliBinary Distillation
open scoped Matrix Kronecker Classical

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Key (m : ℕ) := Word m × Word m

private theorem wordPadMatrix_tensor_mulVec {m : ℕ} {A : Type*} [Fintype A]
    (p : Key m) (F : Matrix A A ℂ) (φ : Word m × A → ℂ) (w : Word m) (a : A) :
    ((wordPadMatrix p ⊗ₖ F) *ᵥ φ) (w,a) =
      (measuredBasisPad p (fun z =>
        (F *ᵥ fun x => φ (z.1,x)) z.2)) (w,a) := by
  change (∑ z : Word m × A, (wordPadMatrix p ⊗ₖ F) (w,a) z * φ z) = _
  rw [Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, wordPadMatrix_entry]
  rw [Finset.sum_eq_single (w+p.1)]
  · simp only [if_true, mul_assoc, ← Finset.mul_sum]
    rfl
  · intro x _ h
    simp only [h, if_false, zero_mul, Finset.sum_const_zero]
  · simp

private theorem directRead_mulVec_spectator {A : Type*} [Fintype A] {v : ℕ}
    (basis : MeasurementBasis) (S : Matrix A A ℂ) (ψ : Report v → A → ℂ)
    (raw : Report v) (a : A) :
    basis.amplitude (fun x => S *ᵥ ψ x) raw a = (S *ᵥ basis.amplitude ψ raw) a := by
  cases basis
  · rfl
  · simp only [MeasurementBasis.amplitude, TrapCode.fourier, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- Exact matrix transport for the native direct X/Z round, with an
arbitrary loaded state and the routed operators for all surviving packets. -/
theorem nativeDirect_clearPadMatrix_transport {A C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (v : ℕ) (π : Equiv.Perm (Positions v)) (basis : MeasurementBasis) (p : Pad (Positions v))
    (P : Matrix (Report v × A) C ℂ) (Q₀ : Matrix C C ℂ) (Q₁ : Matrix A A ℂ)
    (hRoute : ∀ (φ : C → ℂ) (w : Report v) (a : A),
      (P *ᵥ (Q₀ *ᵥ φ)) (w,a) = encrypt π p (fun x => Q₁ *ᵥ (fun y => (P *ᵥ φ) (x,y))) w a) :
    let W := preparePhysicalDirectRead v basis (Equiv.refl _) P
    let U := preparePhysicalDirectRead v basis π P
    W * Q₀ = PauliBinary.sign (if basis = .x then p.x ⬝ᵥ p.z else 0) •
      ((wordPadMatrix (directWordPad v basis p) ⊗ₖ Q₁) * U) := by
  dsimp only
  apply Matrix.mulVec_injective
  funext φ ⟨w,a⟩
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Pi.smul_apply, wordPadMatrix_tensor_mulVec]
  let z := directWordPad v basis p
  let U := preparePhysicalDirectRead v basis π P
  let u := (useReportWord v).symm (w+z.1) ∘ π
  let ψ := fun (x : Report v) (y : A) => (P *ᵥ φ) (x,y)
  have hp := congrFun (preparePhysicalDirectRead_pad_transport v basis π p P (Q₀ *ᵥ φ)
    (fun x => Q₁ *ᵥ ψ x) (hRoute φ)) (w,a)
  refine hp.trans (congrArg (PauliBinary.sign (if basis = .x then p.x ⬝ᵥ p.z else 0) * ·) ?_)
  unfold measuredBasisPad
  congr 1
  change basis.amplitude (fun x => Q₁ *ᵥ ψ x) u a =
    (Q₁ *ᵥ fun y => (U *ᵥ φ) (w+z.1,y)) a
  rw [directRead_mulVec_spectator]
  congr 1
  funext y
  exact (preparePhysicalDirectRead_apply v basis π P φ (w+z.1) y).symm

private theorem measureRawPairs_mulVec_spectator {A : Type*} [Fintype A]
    (v n : ℕ) (S : Matrix A A ℂ) (φ : (Fin n → BellRecord v) → A → ℂ)
    (raw : Fin n → BellRecord v) (a : A) :
    measureRawPairs v n (fun x => S *ᵥ φ x) raw a =
      (S *ᵥ measureRawPairs v n φ raw) a := by
  simp only [measureRawPairs, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The exact two-sided pad transport for a Bell group follows from its
actual endpoint routing. It retains both raw packet words and the joint
surviving ciphertext operator. -/
theorem nativeBell_clearPadMatrix_transport {A C : Type*} [Fintype A] [DecidableEq A] [Fintype C]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (p q : Fin n → Pad (Positions v))
    (P : Matrix ((Fin n → BellRecord v) × A) C ℂ)
    (Q₀ : Matrix C C ℂ) (Q₁ : Matrix A A ℂ)
    (hRoute : ∀ (φ : C → ℂ) (w : Fin n → BellRecord v) (a : A),
      (P *ᵥ (Q₀ *ᵥ φ)) (w,a) = encryptBellPackets v n π p q (fun x =>
        Q₁ *ᵥ (fun y => (P *ᵥ φ) (x,y))) w a) :
    let W := preparePhysicalBellRead v n (Equiv.refl _) P
    let U := preparePhysicalBellRead v n π P
    let phase := ∑ i, let k := (cnotPadUpdate (p i) (q i)).1; k.x ⬝ᵥ k.z
    W * Q₀ = PauliBinary.sign phase •
      ((wordPadMatrix (physicalBellWordPad v n p q) ⊗ₖ Q₁) * U) := by
  dsimp only
  apply Matrix.mulVec_injective
  funext φ ⟨w,a⟩
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Pi.smul_apply, wordPadMatrix_tensor_mulVec]
  let z := physicalBellWordPad v n p q
  let U := preparePhysicalBellRead v n π P
  let u := fun i => let r := (packBellWords v n).symm (w+z.1) i
    (r.1 ∘ π,r.2 ∘ π)
  let ψ := fun (x : Fin n → BellRecord v) (y : A) => (P *ᵥ φ) (x,y)
  have hp := congrFun (preparePhysicalBellRead_pad_transport v n π p q P (Q₀ *ᵥ φ)
    (fun x => Q₁ *ᵥ ψ x) (hRoute φ)) (w,a)
  refine hp.trans (congrArg (PauliBinary.sign (∑ i, let k := (cnotPadUpdate (p i) (q i)).1;
    k.x ⬝ᵥ k.z) * ·) ?_)
  unfold measuredBasisPad
  congr 1
  change measureRawPairs v n (fun x => Q₁ *ᵥ ψ x) u a =
    (Q₁ *ᵥ fun y => (U *ᵥ φ) (w+z.1,y)) a
  rw [measureRawPairs_mulVec_spectator]
  congr 1
  funext y
  exact (preparePhysicalBellRead_apply v n π P φ (w+z.1) y).symm

end QSampVerif.CCZInjection
