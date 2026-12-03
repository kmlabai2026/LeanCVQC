import Theorems.Lem_QSampVerif_CCZNativeBareBranchMatrix
import Theorems.Lem_QSampVerif_CCZDecoderJointBudget

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3200
set_option maxHeartbeats 1200000

namespace QSampVerif.CCZInjection

open TrapCode Distillation TriorthogonalCCZ
open scoped Matrix Classical MatrixOrder ComplexOrder

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

/-- The initial three magic and three data addresses, in their actual
order in the physical invocation. -/
def nativeUseBadInputSplit (v : ℕ) : RegisterBasis v 6 ≃ CoordinateTriple v × CoordinateTriple v :=
  (Equiv.arrowCongr (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (Equiv.refl (Report v))).symm.trans
    (Equiv.sumArrowEquivProdArrow (Fin 3) (Fin 3) (Report v))

private def inputEquiv (v : ℕ) : NativeUseBareTime v 0 Unit ≃ CoordinateTriple v × CoordinateTriple v where
  toFun x := nativeUseBadInputSplit v x.1
  invFun x := ((nativeUseBadInputSplit v).symm x,Fin.elim0,())
  left_inv x := by
    rcases x with ⟨a,r,⟨⟩⟩
    apply Prod.ext ((nativeUseBadInputSplit v).symm_apply_apply a)
    exact Prod.ext (funext fun j => j.elim0) rfl
  right_inv := (nativeUseBadInputSplit v).apply_symm_apply

private def outputEquiv (v : ℕ) : NativeUseBareTime v (physicalReadPathEnd 0 10) Unit ≃
    RegisterBasis v 6 × CoordinateTriple v where
  toFun x := (x.2.1,x.1)
  invFun x := (x.2,x.1,())
  left_inv x := by rcases x with ⟨a,r,⟨⟩⟩; rfl
  right_inv _ := rfl

/-- Tensor an arbitrary physical magic ket in front of the three
working data packets. The magic can vary with the trap permutation. -/
noncomputable def nativeUseBadMagicSupply (v : ℕ) (magic : CoordinateTriple v → ℂ) :
    Matrix (NativeUseBareTime v 0 Unit) (CoordinateTriple v) ℂ :=
  fun x d => magic (inputEquiv v x).1 * if (inputEquiv v x).2 = d then 1 else 0

theorem nativeUseBadMagicSupply_apply (v : ℕ) (magic ψ : CoordinateTriple v → ℂ)
    (x : NativeUseBareTime v 0 Unit) :
    (nativeUseBadMagicSupply v magic *ᵥ ψ) x =
      magic (nativeUseBadInputSplit v x.1).1 * ψ (nativeUseBadInputSplit v x.1).2 := by
  unfold nativeUseBadMagicSupply Matrix.mulVec dotProduct
  simp only [mul_assoc,ite_mul,one_mul,zero_mul,← Finset.mul_sum]
  rw [Finset.sum_ite_eq]
  exact congrArg _ (if_pos (Finset.mem_univ _))

theorem nativeUseBadMagicSupply_mass (v : ℕ) (magic ψ : CoordinateTriple v → ℂ) :
    nativePlainMass (nativeUseBadMagicSupply v magic *ᵥ ψ) = nativePlainMass magic * nativePlainMass ψ := by
  unfold nativePlainMass
  rw [← Equiv.sum_comp (inputEquiv v).symm]
  simp only [nativeUseBadMagicSupply_apply]
  change (∑ z : CoordinateTriple v × CoordinateTriple v,
    ‖magic (inputEquiv v ((inputEquiv v).symm z)).1 * ψ (inputEquiv v ((inputEquiv v).symm z)).2‖^2) = _
  simp only [Equiv.apply_symm_apply,norm_mul,mul_pow,Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul]

/-- The Kraus operator supported on the flagged data triple, with the
six retired packets retained as exact private outcome coordinates. -/
noncomputable def nativeUseBadWorkingKraus (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (magic : CoordinateTriple v → ℂ) (mask : ∀ k, W v k)
    (b : UseDecodedRecord) (y : NativeUseBareBranchWords v π b 0 10) (retired : RegisterBasis v 6) :
    Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ :=
  (nativeUseBareBranchMatrix (Ref := Unit) v split tr π b mask 0 10 (by decide) y *
    nativeUseBadMagicSupply v magic).submatrix (fun d => (outputEquiv v).symm (retired,d)) id

theorem nativeUseBadWorkingKraus_apply (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (magic : CoordinateTriple v → ℂ) (mask : ∀ k, W v k)
    (b : UseDecodedRecord) (y : NativeUseBareBranchWords v π b 0 10) (retired : RegisterBasis v 6)
    (ψ : CoordinateTriple v → ℂ) (d : CoordinateTriple v) :
    (nativeUseBadWorkingKraus v split tr π magic mask b y retired *ᵥ ψ) d =
      (nativeUseBareBranchMatrix v split tr π b mask 0 10 (by decide) y *ᵥ
        (nativeUseBadMagicSupply v magic *ᵥ ψ)) (d,retired,()) := by
  rw [Matrix.mulVec_mulVec]
  rfl

/-- Summing strict accepted refinements, private words and retired
coordinates gives a genuine subnormalized instrument on the flagged
physical data triple whenever the incoming flagged magic has mass ≤ 1. -/
theorem nativeUseBadWorkingKraus_budget (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (magic : CoordinateTriple v → ℂ) (mask : ∀ k, W v k)
    (hMagic : nativePlainMass magic ≤ 1) :
    let J := (b : UseDecodedRecord) × (NativeUseBareBranchWords v π b 0 10 × RegisterBasis v 6)
    let K (j : J) := nativeUseBadWorkingKraus v split tr π magic mask j.1 j.2.1 j.2.2
    (∑ j : J, (K j)ᴴ * K j) ≤ 1 := by
  dsimp only
  apply finiteKraus_le_of_mass
  intro ψ
  rw [Fintype.sum_sigma]
  have hTerm (b : UseDecodedRecord) (y : NativeUseBareBranchWords v π b 0 10) :
      (∑ r : RegisterBasis v 6, nativePlainMass (nativeUseBadWorkingKraus v split tr π magic mask b y r *ᵥ ψ)) =
        nativePlainMass (nativeUseBareBranchMatrix v split tr π b mask 0 10 (by decide) y *ᵥ
          (nativeUseBadMagicSupply v magic *ᵥ ψ)) := by
    unfold nativePlainMass
    simp only [nativeUseBadWorkingKraus_apply]
    rw [← Equiv.sum_comp (outputEquiv v).symm,Fintype.sum_prod_type]
    rfl
  have hSum : (∑ b : UseDecodedRecord,
      ∑ p : NativeUseBareBranchWords v π b 0 10 × RegisterBasis v 6,
        nativePlainMass (nativeUseBadWorkingKraus v split tr π magic mask b p.1 p.2 *ᵥ ψ)) =
      ∑ b : UseDecodedRecord, ∑ y : NativeUseBareBranchWords v π b 0 10,
        nativePlainMass (nativeUseBareBranchMatrix v split tr π b mask 0 10 (by decide) y *ᵥ
          (nativeUseBadMagicSupply v magic *ᵥ ψ)) := by
    apply Finset.sum_congr rfl
    intro b _
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun y _ => hTerm b y)
  rw [hSum]
  have hMass : nativePlainMass (nativeUseBadMagicSupply v magic *ᵥ ψ) ≤ nativePlainMass ψ := by
    rw [nativeUseBadMagicSupply_mass]
    exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hMagic
  exact (nativeUseBareBranchMatrix_total_mass_le v split tr π mask
    (nativeUseBadMagicSupply v magic *ᵥ ψ)).trans hMass

end QSampVerif.CCZInjection
