import Theorems.Lem_QSampVerif_CCZNativeOriginalArbitraryLeafInput
import Theorems.Lem_QSampVerif_TriorthogonalHonestOutput

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12200

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection PauliBinary
open scoped Matrix Classical

noncomputable section

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Magic (v : ℕ) := authenticatedMagicColumn (v := v) (Equiv.refl _) (fun _ => ⟨0,0⟩)

/-- Moving an original graph CCZ leaf into the unpermuted packet
chart is a basis reindexing and preserves its full Born weight. -/
theorem originalCCZClearPacketColumn_bornWeight (kind : PreparationTreeKind) (hk : kind = .ccz)
    (v : ℕ) (π : Equiv.Perm (Positions v)) (column : Word (kind.resourceRows v) → ℂ) :
    bornWeight (originalCCZClearPacketColumn kind hk v π column) = bornWeight column := by
  let report : Report v ≃ Report v := Equiv.arrowCongr π (Equiv.refl (ZMod 2))
  let E := (Equiv.piCongrRight (fun _ : Fin 3 => report)).trans (originalCCZLeafRegisterEquiv kind hk v).symm
  unfold bornWeight
  exact Fintype.sum_equiv E _ _ (fun _ => rfl)

/-- The original prepared clean CCZ word is the zero-pad, identity-
permutation authenticated magic column in the graph leaf packet chart. -/
theorem originalCCZClearPacketColumn_plain (kind : PreparationTreeKind) (hk : kind = .ccz)
    (v : ℕ) (order : Bool) (π : Equiv.Perm (Fin (3*7^v))) :
    originalCCZClearPacketColumn kind hk v (PreparationTreeKind.reportPerm v π)
      (kind.plainResourceColumn v order π) = Magic v := by
  subst kind
  funext a
  let ρ := PreparationTreeKind.reportPerm v π
  let E := originalCCZLeafRegisterEquiv .ccz rfl v
  let w := E.symm (fun j => a j ∘ ρ.symm)
  let p : Word (PreparationTreeKind.ccz.resourceRows v) × Word (PreparationTreeKind.ccz.resourceRows v) := (0,0)
  have h := PreparationTreeKind.wordPad_plainResourceColumn_ccz v order π p w
  have hE := E.apply_symm_apply (fun j => a j ∘ ρ.symm)
  change PreparationTreeKind.ccz.resourceReportEquiv v (bitsEquiv _ w) = _ at hE
  have hPad : PreparationTreeKind.ccz.binaryResourcePads v p = fun _ => ⟨0,0⟩ := rfl
  rw [wordPadMatrix_apply,hPad,hE] at h
  change PreparationTreeKind.ccz.plainResourceColumn v order π w = _
  have hVal := h
  simp only [p,add_zero,dotProduct,Pi.zero_apply,zero_mul,Finset.sum_const_zero,sign_zero,one_mul] at hVal
  refine hVal.trans ?_
  change authenticatedMagicColumn ρ (fun _ => ⟨0,0⟩) (fun j => a j ∘ ρ.symm) =
    authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩) a
  unfold authenticatedMagicColumn encodeRegister
  apply Finset.sum_congr rfl
  intro b _
  apply congrArg (· * (magicState (b 0,b 1,b 2) : ℂ))
  apply Finset.prod_congr rfl
  intro j _
  have hPerm : (a j ∘ ρ.symm) ∘ ρ = a j := funext fun t => congrArg (a j) (ρ.symm_apply_apply t)
  simp only [cipherBasis,encrypt,rawZIndex,add_zero,zero_dotProduct,sign_zero,one_mul,hPerm]
  rfl

private theorem bornWeight_scaled {I : Type*} [Fintype I] (c : ℂ) (u : I → ℂ) :
    bornWeight (c • u) = ‖c‖^2 * bornWeight u := by
  simp only [bornWeight,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,Finset.mul_sum]

private theorem bornWeight_zero_column {I : Type*} [Fintype I] (u : I → ℂ) (h : bornWeight u = 0) : u = 0 := by
  funext i
  have hPoint : ‖u i‖^2 ≤ bornWeight u :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖u j‖) (Finset.mem_univ i)
  rw [h] at hPoint
  have hZero : ‖u i‖ = 0 := by nlinarith
  exact norm_eq_zero.mp hZero

/-- The normalized clear graph packet depends on its original clear
column and fault flag. Ideal and zero columns use the fixed ideal
magic ket, independently of the sampled physical pad. -/
def originalGraphCCZColumn_unit {v : ℕ} (u : RegisterBasis v 3 → ℂ) (fault : Bool) : RegisterBasis v 3 → ℂ :=
  if fault = false ∨ bornWeight u = 0 then Magic v else ((Real.sqrt (bornWeight u) : ℂ)⁻¹) • u

/-- A canonical normalized graph packet keeps the exact discarded
Born weight and is ideal on the original unfaulted leaf set. -/
theorem originalGraphCCZColumn_normalize_unit {v : ℕ} (u : RegisterBasis v 3 → ℂ) (fault : Bool)
    (hClean : fault = false → ∃ c : ℂ, u = c • Magic v) :
    let ψ := originalGraphCCZColumn_unit u fault
    ∃ c : ℂ, u = c • ψ ∧ bornWeight ψ = 1 ∧ ‖c‖^2 = bornWeight u ∧ (fault = false → ψ = Magic v) := by
  intro ψ
  have hMagic : bornWeight (Magic v) = 1 := authenticatedMagicColumn_weight _ _
  by_cases hGood : fault = false
  · obtain ⟨c,hc⟩ := hClean hGood
    have hψ : ψ = Magic v := if_pos (Or.inl hGood)
    rw [hψ]
    refine ⟨c,hc,hMagic,?_,fun _ => rfl⟩
    rw [hc,bornWeight_scaled,hMagic,mul_one]
  by_cases hZero : bornWeight u = 0
  · have hψ : ψ = Magic v := if_pos (Or.inr hZero)
    rw [hψ]
    refine ⟨0,?_,hMagic,by simp [hZero],fun _ => rfl⟩
    rw [bornWeight_zero_column u hZero,zero_smul]
  let c : ℂ := Real.sqrt (bornWeight u)
  have hψ : ψ = c⁻¹ • u := if_neg (fun h => h.elim hGood hZero)
  rw [hψ]
  have hWeight : 0 ≤ bornWeight u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc : ‖c‖^2 = bornWeight u := by
    simp only [c,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hWeight]
  have hc0 : c ≠ 0 := fun he => hZero (by simpa only [he,norm_zero,zero_pow (by decide : 2 ≠ 0)] using hc.symm)
  refine ⟨c,?_,?_,hc,fun h => (hGood h).elim⟩
  · rw [smul_smul,mul_inv_cancel₀ hc0,one_smul]
  · rw [bornWeight_scaled,norm_inv,inv_pow, hc, inv_mul_cancel₀ hZero]

/-- Normalize an original graph packet column with its exact scalar
weight and ideal clear column on every unfaulted leaf. -/
theorem originalGraphCCZColumn_normalize {v : ℕ} (u : RegisterBasis v 3 → ℂ) (fault : Bool)
    (hClean : fault = false → ∃ c : ℂ, u = c • Magic v) :
    ∃ (c : ℂ) (ψ : RegisterBasis v 3 → ℂ), u = c • ψ ∧ bornWeight ψ = 1 ∧
      ‖c‖^2 = bornWeight u ∧ (fault = false → ψ = Magic v) := by
  obtain ⟨c,h⟩ := originalGraphCCZColumn_normalize_unit u fault hClean
  exact ⟨c,originalGraphCCZColumn_unit u fault,h⟩

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
