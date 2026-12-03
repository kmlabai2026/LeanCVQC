import Theorems.Lem_QSampVerif_CCZNativeReadPadMatrices

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.TrapCode

open PauliBinary
open scoped Matrix Kronecker Classical

/-- Fully physical Pauli pads on the two independently loaded endpoints of
a resource pair, including an arbitrary ordering of data and traps. -/
noncomputable def packetPairPadMatrix (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) : Matrix (Report v × Report v) (Report v × Report v) ℂ :=
  Matrix.of fun a b => if b = (rawZIndex π p a.1,rawZIndex π q a.2) then
    PauliBinary.sign (p.z ⬝ᵥ (a.1+p.x) + q.z ⬝ᵥ (a.2+q.x)) else 0

theorem packetPairPadMatrix_tensor_mulVec {Ref : Type*} [Fintype Ref]
    (v : ℕ) (π : Equiv.Perm (Positions v)) (p q : Pad (Positions v))
    (F : Matrix Ref Ref ℂ) (ψ : (Report v × Report v) × Ref → ℂ) (a b : Report v) (r : Ref) :
    ((packetPairPadMatrix v π p q ⊗ₖ F) *ᵥ ψ) ((a,b),r) =
      encryptPair π p q (fun x y t => (F *ᵥ (fun s => ψ ((x,y),s))) t) a b r := by
  change (∑ t : (Report v × Report v) × Ref, (packetPairPadMatrix v π p q ⊗ₖ F) ((a,b),r) t * ψ t) = _
  rw [Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, packetPairPadMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (rawZIndex π p a,rawZIndex π q b)]
  · simp only [if_true, mul_assoc, ← Finset.mul_sum]
    rfl
  · intro x _ h
    simp only [h, if_false, zero_mul, Finset.sum_const_zero]
  · simp

end QSampVerif.TrapCode

namespace QSampVerif.CCZInjection

open TrapCode PauliBinary Distillation
open scoped Matrix Kronecker Classical

theorem registerPads_tensor_mulVec {Ref : Type*} [Fintype Ref] (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (p : RegisterKeys v n)
    (F : Matrix Ref Ref ℂ) (φ : RegisterBasis v n × Ref → ℂ) (a : RegisterBasis v n) (r : Ref) :
    ((packetBankPadMatrix π p ⊗ₖ F) *ᵥ φ) (a,r) =
      applyRegisterPads π p (fun x t => (F *ᵥ (fun y => φ (x,y))) t) a r := by
  change (∑ z : RegisterBasis v n × Ref, (packetBankPadMatrix π p ⊗ₖ F) (a,r) z * φ z) = _
  rw [Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, packetBankPadMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (fun i => rawZIndex π (p i) (a i))]
  · simp only [if_true, mul_assoc, ← Finset.mul_sum]
    rfl
  · intro x _ h
    simp only [h, if_false, zero_mul, Finset.sum_const_zero]
  · simp

/-- Route the last authenticated packet into the direct X/Z matrix while
keeping the pads of every other packet and the complete spectator. -/
theorem nativeLastPacketPadMatrix_route {Ref : Type*} [Fintype Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v (n+1))
    (T : Matrix Ref Ref ℂ) (φ : RegisterBasis v (n+1) × Ref → ℂ) (raw : Report v)
    (r : RegisterBasis v n × Ref) :
    let P := lastPacketPreparation v n Ref
    let Q₀ := packetBankPadMatrix π keys ⊗ₖ T
    let Q₁ := packetBankPadMatrix π (keys ∘ Fin.castSucc) ⊗ₖ T
    (P *ᵥ (Q₀ *ᵥ φ)) (raw,r) = encrypt π (keys (Fin.last n))
      (fun x => Q₁ *ᵥ (fun a => (P *ᵥ φ) (x,a))) raw r := by
  dsimp only
  let ψ : RegisterBasis v (n+1) → Ref → ℂ := fun a r => (T *ᵥ (fun t => φ (a,t))) r
  have h0 : (packetBankPadMatrix π keys ⊗ₖ T) *ᵥ φ = fun z => applyRegisterPads π keys ψ z.1 z.2 := by
    funext ⟨a,r⟩
    rw [registerPads_tensor_mulVec]
  have h1 (w : Report v) (a : RegisterBasis v n × Ref) :
      ((packetBankPadMatrix π (keys ∘ Fin.castSucc) ⊗ₖ T) *ᵥ (fun z =>
        (lastPacketPreparation v n Ref *ᵥ φ) (w,z))) a =
      applyRegisterPads π (keys ∘ Fin.castSucc) (fun x r => ψ (Fin.snoc x w) r) a.1 a.2 := by
    obtain ⟨a,r⟩ := a
    have hd (z : RegisterBasis v n × Ref) : (lastPacketPreparation v n Ref *ᵥ φ) (w,z) =
        φ (Fin.snoc z.1 w,z.2) := lastPacketPreparation_apply v n (fun x r => φ (x,r)) w z
    simp_rw [hd]
    rw [registerPads_tensor_mulVec]
  rw [h0]
  simp only [encrypt, h1]
  exact lastPacketPreparation_pad_routing v n π keys ψ raw r

/-- Route the input packet and the fresh left endpoint to the physical
Hadamard Bell read. The fresh right endpoint supplies the new working pad. -/
theorem nativeHadamardPadMatrix_route {Ref : Type*} [Fintype Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n)
    (left right : Pad (Positions v)) (keys : RegisterKeys v n) (T : Matrix Ref Ref ℂ)
    (φ : LoadedHadamardBasis v n Ref → ℂ) (raw : Fin 1 → BellRecord v)
    (r : RegisterBasis v n × Ref) :
    let P := loadedHadamardPreparation v n i Ref
    let Q₀ := packetPairPadMatrix v π left right ⊗ₖ (packetBankPadMatrix π keys ⊗ₖ T)
    let Q₁ := packetBankPadMatrix π (Function.update keys i right) ⊗ₖ T
    (P *ᵥ (Q₀ *ᵥ φ)) (raw,r) =
      encryptBellPackets v 1 π (fun _ => keys i) (fun _ => left)
        (fun x => Q₁ *ᵥ (fun a => (P *ᵥ φ) (x,a))) raw r := by
  dsimp only
  let ψ : LoadedHadamardBasis v n Ref → ℂ := fun z => (T *ᵥ (fun t => φ (z.1,z.2.1,t))) z.2.2
  let Q := packetBankPadMatrix π keys ⊗ₖ T
  have h0 : (packetPairPadMatrix v π left right ⊗ₖ Q) *ᵥ φ =
      fun z => encryptPair π left right (fun u d (a : RegisterBasis v n × Ref) =>
        applyRegisterPads π keys (fun y r => ψ ((u,d),y,r)) a.1 a.2) z.1.1 z.1.2 z.2 := by
    funext z
    rw [packetPairPadMatrix_tensor_mulVec]
    congr 1
    funext a b ⟨t,r⟩
    dsimp only [Q]
    rw [registerPads_tensor_mulVec]
  have h1 (w : Fin 1 → BellRecord v) (a : RegisterBasis v n × Ref) :
      ((packetBankPadMatrix π (Function.update keys i right) ⊗ₖ T) *ᵥ (fun z =>
        (loadedHadamardPreparation v n i Ref *ᵥ φ) (w,z))) a =
      applyRegisterPads π (Function.update keys i right)
        (fun y r => ψ (((w 0).2,y i),Function.update y i (w 0).1,r)) a.1 a.2 := by
    obtain ⟨a,r⟩ := a
    simp_rw [loadedHadamardPreparation_apply]
    rw [registerPads_tensor_mulVec]
  change (loadedHadamardPreparation v n i Ref *ᵥ
      ((packetPairPadMatrix v π left right ⊗ₖ Q) *ᵥ φ)) (raw,r) = _
  rw [h0]
  have h := loadedHadamardPreparation_pad_routing v n π i left right keys ψ raw r
  refine h.trans ?_
  congr 1
  funext w a
  exact (h1 w a).symm

/-- For a direct read the exact physical preparation transports the
original pad table to the measured word and the surviving prefix. -/
theorem nativeLoadedDirect_clearPadMatrix_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (basis : MeasurementBasis)
    (keys : RegisterKeys v (n+1)) (T : Matrix Ref Ref ℂ) :
    let P := lastPacketPreparation v n Ref
    let p := keys (Fin.last n)
    let Q₀ := packetBankPadMatrix π keys ⊗ₖ T
    let Q₁ := packetBankPadMatrix π (keys ∘ Fin.castSucc) ⊗ₖ T
    preparePhysicalDirectRead v basis (Equiv.refl _) P * Q₀ =
      PauliBinary.sign (if basis = .x then p.x ⬝ᵥ p.z else 0) •
        ((wordPadMatrix (directWordPad v basis p) ⊗ₖ Q₁) * preparePhysicalDirectRead v basis π P) := by
  dsimp only
  apply nativeDirect_clearPadMatrix_transport
  exact nativeLastPacketPadMatrix_route v n π keys T

/-- For a Hadamard read the exact physical preparation transports the
input and left endpoint pads and preserves the fresh right output pad. -/
theorem nativeLoadedHadamard_clearPadMatrix_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n)
    (left right : Pad (Positions v)) (keys : RegisterKeys v n) (T : Matrix Ref Ref ℂ) :
    let P := loadedHadamardPreparation v n i Ref
    let p : Fin 1 → Pad (Positions v) := fun _ => keys i
    let q : Fin 1 → Pad (Positions v) := fun _ => left
    let Q₀ := packetPairPadMatrix v π left right ⊗ₖ (packetBankPadMatrix π keys ⊗ₖ T)
    let Q₁ := packetBankPadMatrix π (Function.update keys i right) ⊗ₖ T
    let phase := ∑ j, let k := (cnotPadUpdate (p j) (q j)).1; k.x ⬝ᵥ k.z
    preparePhysicalBellRead v 1 (Equiv.refl _) P * Q₀ =
      PauliBinary.sign phase •
        ((wordPadMatrix (physicalBellWordPad v 1 p q) ⊗ₖ Q₁) * preparePhysicalBellRead v 1 π P) := by
  dsimp only
  apply nativeBell_clearPadMatrix_transport
  exact nativeHadamardPadMatrix_route v n π i left right keys T

end QSampVerif.CCZInjection
