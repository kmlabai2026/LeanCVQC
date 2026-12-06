import Theorems.Lem_QSampVerif_CCZNativeOriginalArbitraryParentBudget
import Theorems.Lem_QSampVerif_TriorthogonalDecoderState

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript PauliBinary
open scoped Classical Matrix

private abbrev Children (v : ℕ) := Fin 14 → RegisterBasis v 3

private def outerPhysicalBasis : Qubits 42 ≃ Blocks Physical :=
  let A := ((bitsEquiv 42).symm.trans ((Equiv.arrowCongr (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm
    (Equiv.refl (ZMod 2))).trans (Equiv.curry _ _ _)))
  A.trans ⟨fun t => (t 0,t 1,t 2),fun t => ![t.1,t.2.1,t.2.2],
    fun t => by funext j; fin_cases j <;> rfl,fun _ => rfl⟩

private def outerEncoderBasis : Equiv.Perm Physical where
  toFun x := x ᵥ* encoderMatrix
  invFun x := x ᵥ* decoderMatrix
  left_inv x := by
    change (x ᵥ* encoderMatrix) ᵥ* decoderMatrix = x
    rw [Matrix.vecMul_vecMul,encoder_mul_decoder,Matrix.vecMul_one]
  right_inv x := by
    change (x ᵥ* decoderMatrix) ᵥ* encoderMatrix = x
    rw [Matrix.vecMul_vecMul,decoder_mul_encoder,Matrix.vecMul_one]

private def outerSeedBasis : Physical ≃ (Fin 5 → ZMod 2) × (Fin 9 → ZMod 2) :=
  (Equiv.arrowCongr (finSumFinEquiv : Fin 5 ⊕ Fin 9 ≃ Fin 14).symm (Equiv.refl (ZMod 2))).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

private theorem outerEncodedPlus_weight : (∑ a : Qubits 42, ‖outerEncodedPlus a‖ ^ 2) = 1 := by
  let B := outerPhysicalBasis
  let E := outerEncoderBasis.prodCongr (outerEncoderBasis.prodCongr outerEncoderBasis)
  let F : Blocks Physical ≃ Blocks (Fin 5 → ZMod 2) × Blocks (Fin 9 → ZMod 2) :=
    ⟨fun p => (((outerSeedBasis p.1).1,(outerSeedBasis p.2.1).1,(outerSeedBasis p.2.2).1),
        ((outerSeedBasis p.1).2,(outerSeedBasis p.2.1).2,(outerSeedBasis p.2.2).2)),
      fun p => (outerSeedBasis.symm (p.1.1,p.2.1),outerSeedBasis.symm (p.1.2.1,p.2.2.1),
        outerSeedBasis.symm (p.1.2.2,p.2.2.2)),
      fun p => by simp only [Equiv.symm_apply_apply,Prod.eta],
      fun p => by simp only [Equiv.apply_symm_apply,Prod.eta]⟩
  let c : ℝ := (Real.sqrt 2)⁻¹
  let ψ (_ : Blocks Logical) (_ : Unit) : ℂ := (c : ℂ)^6
  let f (p : Blocks Physical) := ‖encodeThree ψ p ()‖ ^ 2
  have hEntry (p : Blocks Physical) : f (E p) = if (F p).2 = 0 then c^30 else 0 := by
    let z : Blocks (Fin 9 → ZMod 2) := (decoderZeros p.1,decoderZeros p.2.1,decoderZeros p.2.2)
    have h := decoderPullback_encodeThree ψ p ()
    change encodeThree ψ (E p) () = if z = 0 then (((Real.sqrt 8)⁻¹ : ℝ) : ℂ)^3 * (c : ℂ)^6 else 0 at h
    change ‖encodeThree ψ (E p) ()‖ ^ 2 = if z = 0 then c^30 else 0
    rw [h]
    have hScale : ((Real.sqrt 8)⁻¹ : ℝ) = c^3 := by
      have hs : Real.sqrt 8 = Real.sqrt 2^3 := by
        rw [show (8 : ℝ) = 2*2*2 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2*2),
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      rw [hs, inv_pow]
    rw [hScale,Complex.ofReal_pow]
    have hC : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg _)
    split <;> simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    ring
  have hTotal : (∑ p : Blocks (Fin 5 → ZMod 2) × Blocks (Fin 9 → ZMod 2), if p.2 = 0 then c^30 else 0) = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,nsmul_eq_mul]
    have hc : c^2 = (2 : ℝ)⁻¹ := by
      unfold c
      rw [inv_pow,Real.sq_sqrt (by norm_num)]
    rw [show c^30 = (c^2)^15 by ring,hc]
    norm_num
  calc
    _ = ∑ a : Qubits 42, f (B a) := Finset.sum_congr rfl fun a _ => by
      have hB : B a = transversalBasis a := rfl
      rw [hB]
      simp only [outerEncodedPlus,f,ψ,c,mul_one]
    _ = ∑ p : Blocks Physical, f p := Equiv.sum_comp B f
    _ = ∑ p : Blocks Physical, f (E p) := (Equiv.sum_comp E f).symm
    _ = ∑ p : Blocks Physical, if (F p).2 = 0 then c^30 else 0 := Finset.sum_congr rfl fun p _ => hEntry p
    _ = _ := (Equiv.sum_comp F (fun p => if p.2 = 0 then c^30 else 0)).trans hTotal

private theorem separatedSupply_weight {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
    (E : X ≃ A × B) (φ : X → ℂ) (ψ : A → ℂ) (supply : B → ℂ)
    (hφ : ∀ x, φ x = supply (E x).2 * ψ (E x).1) (hSupply : nativePlainMass supply = 1) :
    nativePlainMass φ = nativePlainMass ψ := by
  let f (a : A × B) := ‖supply a.2 * ψ a.1‖ ^ 2
  have h : (∑ a : A × B, f a) = nativePlainMass ψ := by
    rw [Fintype.sum_prod_type]
    unfold nativePlainMass at hSupply ⊢
    simp only [f,norm_mul,mul_pow,← Finset.sum_mul,hSupply,one_mul]
  exact (Finset.sum_congr rfl (fun x _ => congrArg (fun z : ℂ => ‖z‖ ^ 2) (hφ x))).trans
    ((Equiv.sum_comp E f).trans h)

private noncomputable def originalNodeEncodedPlus (v : ℕ) (a : RegisterBasis v 42) : ℂ :=
  encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun b (_ : Unit) => outerEncodedPlus b) a ()

private theorem originalNodeEncodedPlus_weight (v : ℕ) : nativePlainMass (originalNodeEncodedPlus v) = 1 := by
  unfold originalNodeEncodedPlus nativePlainMass
  rw [encodeRegister_total_weight]
  exact outerEncodedPlus_weight

private def originalNodeBareWorkingBasis (v : ℕ) :
    NativeUseLayerBareRegister v 0 Unit ≃ Children v × RegisterBasis v 42 :=
  let A := nativeUseBareInitialEquiv v Unit
  let B : RegisterBasis v 6 ≃ RegisterBasis v 3 × RegisterBasis v 3 :=
    (Equiv.arrowCongr (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm (Equiv.refl (Report v))).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  let C := (Equiv.piCongrRight fun _ : Fin 14 => B).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  let E : Fin 42 ≃ Fin 14 × Fin 3 := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm.trans (Equiv.prodComm _ _)
  let D : Children v ≃ RegisterBasis v 42 :=
    (Equiv.curry _ _ (Report v)).symm.trans (Equiv.arrowCongr E.symm (Equiv.refl _))
  (A.trans (Equiv.prodUnique _ Unit)).trans (C.trans ((Equiv.refl _).prodCongr D))

private theorem originalNodeBareWorkingBasis_children {v : ℕ} (x : NativeUseLayerBareRegister v 0 Unit) :
    (originalNodeBareWorkingBasis v x).1 = fun i j => ((nativeUseBareInitialEquiv v Unit x).1 i) (j.castAdd 3) := rfl

private theorem originalNodeBareWorkingBasis_encoder {v : ℕ} (x : NativeUseLayerBareRegister v 0 Unit) :
    (originalNodeBareWorkingBasis v x).2 = fun j =>
      let f : Fin 3 × Fin 14 := finProdFinEquiv.symm j
      ((nativeUseBareInitialEquiv v Unit x).1 f.2) (f.1.natAdd 3) := rfl

private theorem originalNodeBareWorkingBasis_factor {v : ℕ} (ψ : Children v → ℂ) (x : NativeUseLayerBareRegister v 0 Unit) :
    originalNodeBareWorkingColumn v (fun u (_ : Unit) => ψ u) x =
      originalNodeEncodedPlus v (originalNodeBareWorkingBasis v x).2 * ψ (originalNodeBareWorkingBasis v x).1 := by
  rw [originalNodeBareWorkingBasis_children,originalNodeBareWorkingBasis_encoder]
  rcases x with ⟨a,⟨⟩⟩
  unfold originalNodeBareWorkingColumn originalNodeBareEncoderData originalNodeEncodedPlus
  rfl

/-- The joint original child bank gains exactly the normalized encoded
plus supply on its independent, original working coordinates. -/
theorem originalNodeBareWorkingColumn_weight {v : ℕ} (ψ : Children v → ℂ) :
    nativePlainMass (originalNodeBareWorkingColumn v (fun u (_ : Unit) => ψ u)) = nativePlainMass ψ :=
  separatedSupply_weight (originalNodeBareWorkingBasis v) _ ψ (originalNodeEncodedPlus v)
    (originalNodeBareWorkingBasis_factor ψ) (originalNodeEncodedPlus_weight v)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
