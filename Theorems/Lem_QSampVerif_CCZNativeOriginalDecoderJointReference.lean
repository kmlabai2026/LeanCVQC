import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderReference
import Theorems.Lem_QSampVerif_MBQCPrivateRecordFactors

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Width (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev Word (v : ℕ) := NativeMeasuredWord (Width v)
private abbrev Bank (v k : ℕ) := OriginalDecoderRemaining k → BellRecord v

private noncomputable def decoderOutsideMatrix {v : ℕ} {Ref : Type*}
    (Ω : Matrix Ref Ref ℂ) (k : ℕ) : Matrix (OriginalDecoderBasis v Ref k) (OriginalDecoderBasis v Ref k) ℂ :=
  (1 : Matrix (Bank v k) (Bank v k) ℂ) ⊗ₖ Ω

/-- Every original Bell preparation leaves the arbitrary external
matrix in its original coordinates. -/
theorem originalDecoderPrepareAt_intertwinesReference {v : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (Ω : Matrix Ref Ref ℂ) (k : ℕ) (hk : k < 11) :
    let W := originalDecoderPrepareAt v Ref π k
    ((1 : Matrix (Word v) (Word v) ℂ) ⊗ₖ decoderOutsideMatrix Ω (k+1)) * W =
      W * decoderOutsideMatrix Ω k := by
  intro W
  apply Matrix.mulVec_injective
  funext ξ ⟨w,a,r⟩
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,identity_kronecker_mulVec_fiber]
  unfold decoderOutsideMatrix
  rw [identity_kronecker_mulVec_fiber]
  let E := originalDecoderBasisSplit v Ref k hk
  let P := originalDecoderSplitMatrix v Ref k hk
  change (Ω *ᵥ fun z => (W *ᵥ ξ) (w,a,z)) r =
    (W *ᵥ (decoderOutsideMatrix Ω k *ᵥ ξ)) (w,a,r)
  let raw (j : Fin 1) :=
    let t := (packBellWords v 1).symm w j
    (t.1 ∘ π,t.2 ∘ π)
  have hW (ζ : OriginalDecoderBasis v Ref k → ℂ) (z : Ref) :
      (W *ᵥ ζ) (w,a,z) = measureRawPairs v 1 (fun x s => (P *ᵥ ζ) (x,(a,s))) raw z := by
    change (originalDecoderPrepareAt v Ref π k *ᵥ ζ) (w,a,z) = _
    rw [originalDecoderPrepareAt,dif_pos hk]
    exact preparePhysicalBellRead_apply v 1 π P ζ w (a,z)
  simp only [hW]
  let ψ (x : Fin 1 → BellRecord v) (z : Ref) := ξ (E.symm (x,(a,z)))
  have hInner (x : Fin 1 → BellRecord v) (z : Ref) :
      (P *ᵥ (decoderOutsideMatrix Ω k *ᵥ ξ)) (x,(a,z)) = (Ω *ᵥ ψ x) z := by
    rw [originalDecoderSplitMatrix_apply]
    change (decoderOutsideMatrix Ω k *ᵥ ξ) ((E.symm (x,(a,z))).1,z) = _
    unfold decoderOutsideMatrix
    rw [identity_kronecker_mulVec_fiber]
    rfl
  have hOuter (x : Fin 1 → BellRecord v) (z : Ref) : (P *ᵥ ξ) (x,(a,z)) = ψ x z :=
    originalDecoderSplitMatrix_apply k hk ξ (x,(a,z))
  simp only [hInner,hOuter]
  exact (measureRawPairs_mulVec_spectator v 1 Ω ψ raw r).symm

/-- The original unmeasured packet bank is maximally mixed, while the
external reference is arbitrary and can be entangled with the prover. -/
noncomputable def originalDecoderJointReference {v : ℕ} {Ref : Type*}
    (Ω : Matrix Ref Ref ℂ) (k : ℕ) : Matrix (OriginalDecoderBasis v Ref k) (OriginalDecoderBasis v Ref k) ℂ :=
  (Fintype.card (Bank v k) : ℂ)⁻¹ • decoderOutsideMatrix Ω k

/-- At the end of the original decoder the Bell bank is empty, so
the joint reference is precisely the original retained reference in
the final physical chart. -/
theorem originalDecoderJointReference_terminal {v : ℕ} {Ref : Type*} (Ω : Matrix Ref Ref ℂ) :
    originalDecoderJointReference (v := v) Ω 11 =
      Ω.submatrix (originalDecoderFinalBasis v Ref) (originalDecoderFinalBasis v Ref) := by
  let _ : Unique (Bank v 11) :=
    ⟨⟨fun i => (Nat.not_le_of_lt i.val.isLt i.property).elim⟩,
      fun a => funext fun i => (Nat.not_le_of_lt i.val.isLt i.property).elim⟩
  ext x y
  have he : x.1 = y.1 := Subsingleton.elim _ _
  simp only [originalDecoderJointReference,decoderOutsideMatrix,Fintype.card_unique,Nat.cast_one,
    inv_one,one_smul,Matrix.kroneckerMap_apply,Matrix.one_apply,if_pos he,one_mul,Matrix.submatrix_apply]
  rfl

theorem originalDecoderJointReference_transport {v : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (Ω : Matrix Ref Ref ℂ) (k : ℕ) (hk : k < 11) :
    nativePreparedPacketReference (originalDecoderPrepareAt v Ref π k) (originalDecoderJointReference Ω (k+1)) =
      originalDecoderJointReference Ω k := by
  let W := originalDecoderPrepareAt v Ref π k
  let E := (originalDecoderBasisSplit v Unit k hk).trans ((packBellWords v 1).prodCongr (Equiv.refl _))
  have hCard : Fintype.card (Bank v k) = Fintype.card (Word v) * Fintype.card (Bank v (k+1)) := by
    have h := Fintype.card_congr E
    simpa only [OriginalDecoderBasis,Fintype.card_prod,Fintype.card_unit,mul_one] using h
  have hW : Wᴴ * W = 1 := originalDecoderPrepareAt_isometry v Ref π k hk
  have hΓ := originalDecoderPrepareAt_intertwinesReference π Ω k hk
  dsimp only at hΓ
  unfold nativePreparedPacketReference originalDecoderJointReference
  dsimp only
  change Wᴴ * (((Fintype.card (Word v) : ℂ)⁻¹ • (1 : Matrix (Word v) (Word v) ℂ)) ⊗ₖ
    ((Fintype.card (Bank v (k+1)) : ℂ)⁻¹ • decoderOutsideMatrix Ω (k+1))) * W = _
  rw [Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_assoc,hΓ,← Matrix.mul_assoc,hW,Matrix.one_mul,hCard,Nat.cast_mul,mul_inv_rev, mul_comm]

/-- The exact original adaptive decoder conserves the joint reference
mass across the entire eleven-round native raw and Pauli history. -/
theorem originalDecoderDirectHistory_joint_reference {v n : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (Ω : Matrix Ref Ref ℂ) (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (initial : Transcript)
    (G : Matrix (Qubits n) (OriginalDecoderBasis v Ref 0) ℂ) :
    let m : ℕ → ℕ := fun _ => Width v
    letI := nativePacketPauliHistoryFintype m step 11
    let select (j : ℕ) (_ : Transcript) := fun raw : Qubits (step j).outW.length => originalDecoderBellSelector v cap raw
    let W (j : ℕ) (_ : Transcript) := originalDecoderPrepareAt v Ref (Equiv.refl _) j
    (∑ hist : NativePacketPauliHistory m step 11,
      refMass (originalDecoderJointReference Ω 11)
        (nativePreparedPacketDirectHistoryOperator m step select next initial W G 11 hist)) =
      refMass (originalDecoderJointReference Ω 0) G := by
  intro m select W
  apply nativePreparedPacketDirectHistory_reference_on m step select next initial W G
    (fun j => originalDecoderJointReference Ω j) 11
  intro j hj tr
  exact (originalDecoderJointReference_transport (Equiv.refl _) Ω j hj).symm

end QSampVerif.TriorthogonalCCZ
